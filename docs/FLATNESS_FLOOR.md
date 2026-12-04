# Flatness Floor: Finite-Resolution Normal Coordinates and Measurement Back-Reaction

Date: 4 December 2026
Prompting observation (Ian Todd, 4 Dec 2026): *"the flatter you make spacetime the more closely you have to measure it, so that doesn't really work, not holistically."*
Formal companion: `lean/mathlib/Unification/Curvature/FlatnessFloor.lean` (built on `Unification/Geometry.lean`, `Unification/Curvature.lean`, `Unification/EntanglementEquilibrium.lean`, and `Unification/MeasuredSpacetime.lean`).

---

## 1. Core Observation

Classical general relativity achieves local flatness by taking the limit $\ell \to 0$ in Riemann normal coordinates (RNC) around a point $p$:

$$g_{ab}(p + v) = \eta_{ab} - \frac{1}{3} R_{aibj}(p)\, v^i v^j + O(|v|^3).$$

On a ball of radius $\ell$, the metric deviates from Minkowski by $O(|R|\,\ell^2) = O((\ell/L)^2)$, where $L \sim |R|^{-1/2}$ is the local curvature radius. Sending $\ell \to 0$ drives this deviation to zero.

Operationally, however, resolving a patch of size $\ell$ is not free:

1. **Thermodynamic / Unruh–Landauer resolution floor.** The modeled measurer has Unruh temperature $T = \hbar c / (2\pi \ell)$ in units with $k_B = 1$. In its bath, erasing a uniform bit to a point mass dissipates at least $\hbar c \ln 2 / (2\pi \ell)$ of heat (`Unification.MeasuredSpacetime.bit_cost_ge`). This heat bound diverges as $\ell \to 0^+$ (`bit_cost_tendsto_atTop`). If the erasure heat is at most $E_{\max} > 0$, the resolution length satisfies $\ell \ge \hbar c \ln 2 / (2\pi E_{\max}) > 0$ (`resolution_lower_bound_of_landauer_budget`).
2. **Gravitational self-energy / probe back-reaction (named UV input).** Localising a probe to scale $\ell$ requires energy $E \sim \hbar c / \ell$. Its gravitational (Schwarzschild) radius is $r_s \sim G E / c^4 \sim (G\hbar/c^3)/\ell = \ell_P^2 / \ell$, producing a dimensionless metric perturbation on the patch of size

$$h_{\text{probe}}(\ell) \sim \frac{r_s}{\ell} \sim \left(\frac{\ell_P}{\ell}\right)^2.$$

The flatness floor is conditional on a two-term error model. For positive $c_1,c_2,L,\ell_P$, assume the curvature error equals $c_1(\ell/L)^2$ and the probe error equals $c_2(\ell_P/\ell)^2$ at each $\ell>0$. Their sum is

$$\varepsilon_{\text{flat}}(\ell) = c_1 \left(\frac{\ell}{L}\right)^2 + c_2 \left(\frac{\ell_P}{\ell}\right)^2.$$

The modeled sum satisfies the positive lower bound

$$\varepsilon_{\text{flat}}(\ell) \ge 2\sqrt{c_1 c_2}\,\frac{\ell_P}{L} > 0,$$

with equality at $\ell_* = (c_2 / c_1)^{1/4}\sqrt{\ell_P L}$. Shrinking $\ell$ increases the modeled error below $\ell_*$ and decreases it above $\ell_*$. The threshold equals $\sqrt{\ell_P L}$ when $c_1 = c_2$, and the minimum is $2\ell_P / L$ when both coefficients are one.

In `FlatnessFloor.lean`, `FlatnessTradeoffInput` states both error laws explicitly as `curvError_eq` and `probeError_eq`. The RNC theorem `rnc_metric_dev_le_riemann_sq` gives only an upper bound on metric deviation. A positive lower bound on the actual metric deviation would require separate evidence. The energy-budget theorem bounds the resolution length and applies equally in exactly flat spacetime.

---

## 2. What Is Formalised in Lean (`Unification/Curvature/FlatnessFloor.lean`)

- **Part (a) — Exact RNC second partials and finite-ball remainder bounds:**
  - `RiemannNormalAt m p` extends `NormalAt m p` ($g(p)=\eta$, $\partial g(p)=0$) with the radial-geodesic condition $\partial_{(k}\Gamma^a{}_{ij)}(p) = 0$.
  - `rnc_second_partial_metric`: $\partial_i \partial_j g_{ab}(p) = -\frac{1}{3}(R_{aibj}(p) + R_{ajbi}(p))$.
  - `metric_dev_le_of_normalAt_hessian`: under `NormalAt m p` and a uniform Hessian bound $|\partial_j \partial_i g_{ab}| \le M_2$ on the segment $[p, x]$ with $\|x - p\|_\infty \le \ell$, $|g_{ab}(x) - \eta_{ab}| \le \frac{d^2}{2} M_2 \ell^2$.
  - `rnc_metric_taylor_remainder`: under `RiemannNormalAt m p` and a uniform third-partial bound $|\partial_k \partial_j \partial_i g_{ab}| \le M_3$ on $[p, x]$,
    $$\left|g_{ab}(x) - \eta_{ab} + \frac{1}{3}\sum_{i,j} R_{aibj}(p)(x_i - p_i)(x_j - p_j)\right| \le \frac{d^3}{6} M_3 \ell^3.$$
  - `rnc_metric_dev_le_riemann_sq`: when curvature dominates its variation across the ball ($d\, M_3 \ell \le \alpha R_{\max}$),
    $$|g_{ab}(x) - \eta_{ab}| \le \frac{d^2 (2 + \alpha)}{6} R_{\max}\,\ell^2.$$
  - `normalAt_alone_not_rnc_bound`: mechanized 1D flat counterexample ($g_{00}(x) = -(1 + x^2)$, `riemann = 0` everywhere, `NormalAt` at $0$, yet $|g_{00}(\ell) - \eta_{00}| = \ell^2 > 0$).
- **Part (b) — Finite-resolution Jacobson / entanglement equilibrium with remainder kept:**
  - `symm_entry_bound_of_restFrame_bound` (quantitative timelike lemma): for $d \ge 2$, symmetric $M$, and $\varepsilon \ge 0$, if $|u^\top M u| \le \varepsilon$ on all future unit timelike rest frames $u$, then $|M_{ab}| \le \frac{1333}{180}\varepsilon$ for all $a, b$.
  - `FiniteBallVariation d`: retains explicit finite-scale remainders `areaRemainder` ($\rho_A$) and `modularRemainder` ($\rho_K$) at fixed $\ell > 0$ (no $\ell \to 0$ limit).
  - `finite_ball_equilibrium_residual`: $\delta S_{\text{area}}(u) + \delta S_{\text{matter}}(u) = 0 \iff u^\top E u = 8\pi G_N \rho_K(u) - \rho_A(u)$, where $E = G + (\lambda + 8\pi G_N X)\eta - 8\pi G_N T$.
  - `finite_ball_einstein_entry_bound` assumes $d \ge 2$ and entropy stationarity $\delta S_{\text{area}}(u) + \delta S_{\text{matter}}(u) = 0$ in every rest frame (`hEq`). If $|8\pi G_N \rho_K(u) - \rho_A(u)| \le \varepsilon$ in every rest frame for $\varepsilon \ge 0$, then $|E_{ab}| \le \frac{1333}{180}\varepsilon$ componentwise.
  - `finite_ball_zero_remainder_recovers_exact` also assumes $d \ge 2$ and stationarity in every rest frame (`hEq`). If both remainders vanish in every rest frame, the exact Einstein equation $E = 0$ follows.
- **Part (c) — Energy-budget floor and named trade-off input:**
  - `resolution_lower_bound_of_landauer_budget` gives $\ell \ge \hbar c \ln 2 / (2\pi E_{\max}) > 0$ whenever the positive budget $E_{\max}$ covers the Landauer heat bound.
  - `FlatnessTradeoffInput.tradeoff_lower_bound`, `tradeoff_attained`, and `tradeoff_unit_optimal` give the lower bound, attainment, and unit-coefficient specialization for the two assumed error laws.

---

## 3. Literature Check: Is $(\ell/L)^2 + (\ell_P/\ell)^2 \to \ell_* \sim \sqrt{\ell_P L}$ in the Literature?

Every citation below is tagged **Verified** (checked via web search on 4 Dec 2026) or **Unverified** (not opened in full text; exact equations/page numbers not independently checked against the PDF).

### 3.1 Bronstein (1936) and Mead (1964) — UV minimal-length barrier
- **Bronstein (1936)** — *Verified bibliographic record; full text not opened (details beyond summary unverified).*
  Matvei Bronstein, *"Quantentheorie schwacher Gravitationsfelder"*, *Physikalische Zeitschrift der Sowjetunion* **9**(2–3), 140–157 (1936); English translation by M. A. Kurkov (ed. S. Deser, note by S. Deser & A. A. Starobinsky) republished in *Gen. Relativ. Gravit.* **44**, 267–283 (2012). Historical analysis (*verified*): Gennadii E. Gorelik, *"Matvei Bronstein and quantum gravity: 70th anniversary of the unsolved problem"*, *Physics-Uspekhi* **48**(10), 1039–1053 (2005), DOI `10.1070/PU2005v048n10ABEH005820`.
  - **Relation to trade-off:** Bronstein established the *UV half* of the problem — concentrating mass/energy into a small region to measure the gravitational field triggers gravitational back-reaction / collapse, barring arbitrarily small-scale measurements of the metric ($\ell \gtrsim \ell_P$). We did **not** find evidence in the secondary summaries that Bronstein balanced probe back-reaction against a classical background curvature radius $L$ to derive $\ell_* \sim \sqrt{\ell_P L}$.
- **Mead (1964)** — *Verified bibliographic record; full text not opened.*
  C. Alden Mead, *"Possible Connection Between Gravitation and Fundamental Length"*, *Phys. Rev.* **135**, B849–B862 (1964), DOI `10.1103/PhysRev.135.B849`.
  - **Relation to trade-off:** Derives an irreducible position uncertainty $\Delta x \gtrsim \ell_P$ from Heisenberg microscopy plus gravitational interaction of the probe, again establishing the UV barrier rather than an IR–UV curvature trade-off.

### 3.2 Minimal-length and GUP reviews
- **Garay (1995)** — *Verified bibliographic record; full text not opened.*
  Luis J. Garay, *"Quantum gravity and minimum length"*, *Int. J. Mod. Phys. A* **10**(02), 145–165 (1995), `arXiv:gr-qc/9403008`.
- **Hossenfelder (2013)** — *Verified bibliographic record; full text not opened.*
  Sabine Hossenfelder, *"Minimal Length Scale Scenarios for Quantum Gravity"*, *Living Reviews in Relativity* **16**, 2 (2013), `arXiv:1203.6191`, DOI `10.12942/lrr-2013-2`.
- **Relation to trade-off:** The Generalized Uncertainty Principle (GUP) reviewed by Garay and Hossenfelder has the algebraic AM-GM form $\Delta x \gtrsim \hbar / \Delta p + \alpha \ell_P^2 \Delta p / \hbar$, minimised at $\Delta p \sim \hbar/\ell_P$ to yield $\Delta x_{\min} \sim \ell_P$. That balances *Heisenberg wave diffraction* against *probe gravity* on a flat background (both scales UV-driven), yielding $\ell_P$ rather than $\sqrt{\ell_P L}$.

### 3.3 Clock-measurement bounds and mesoscopic $\sqrt{\ell_P L}$ scalings
- **Salecker & Wigner (1958), Károlyházy (1966), Ng & van Dam (1994)** — *Authors/years and Ng–van Dam title/journal ("Limit to Space-Time Measurement", Mod. Phys. Lett. A, 1994) verified via search summaries; exact volume/page numbers and primary texts unverified.*
  - **Crucial difference in exponent:** Balancing quantum spreading of a clock of mass $m$ over distance $L$ against the clock's Schwarzschild bound yields $\delta L \sim \ell_P^{2/3} L^{1/3}$ (cube-root scaling), **not** $\sqrt{\ell_P L}$.
- **Verlinde & Zurek (2021)** — *Verified in the primary paper.* Equation (5) of *Observational Signatures of Quantum Gravity in Interferometers* gives $\langle (\delta L)^2 \rangle \propto \ell_P L$ in a longitudinal white-noise model, and Eq. (23) recovers the scaling under their holographic model. The RMS fluctuation scales as $\sqrt{\ell_P L}$, with $L$ the interferometer arm length. In the trade-off above, the same scaling describes a patch radius obtained by minimizing the modeled error over $\ell$, with $L$ the background curvature length. [Verlinde and Zurek, arXiv:1902.08207v2](https://arxiv.org/abs/1902.08207v2)

### 3.4 Jacobson (2016) small-ball window
- **Jacobson (2016)** — *Scale hierarchy verified in the primary paper.*
  Ted Jacobson, *"Entanglement Equilibrium and the Einstein Equation"*, *Phys. Rev. Lett.* **116**, 201101 (2016). [Jacobson, arXiv:1505.04753](https://arxiv.org/abs/1505.04753)
  - Jacobson takes the geodesic ball radius $\ell$ well below the curvature, excitation, and matter-theory scales and well above the scale where quantum gravity becomes strong. Taking the Planck length as that UV scale, the curvature and UV restrictions read
    $$\ell_P \ll \ell \ll L_{\text{curv}}.$$
    The unit-coefficient optimum $\ell_* = \sqrt{\ell_P L}$ is the logarithmic midpoint of this window with $L = L_{\text{curv}}$.
- **Banihashemi & Jacobson (2018)** — *Verified in the APS meeting abstract.* *Blurry Einstein Equation* describes corrections to the entanglement-derived Einstein equation suppressed by $\ell_P/L$, with $L$ the curvature length. This is a precedent for the same dimensionless resolution scaling. The abstract gives a correction scale for the field equation and leaves the proposed two-term metric-error functional unestablished. [Banihashemi and Jacobson, APS April Meeting abstract](https://meetings-archive.aps.org/apr/2018/d13/2/)

The exact two-term metric-error model in §1 remains unlocated in the sources checked for this survey.

---

## 4. Which Readings Fail, and What Remains Untried

A failed formalisation reading is not the physical idea failing; it pinpoints which mathematical hypotheses are genuinely required.

### 4.1 Readings that fail
1. **"`NormalAt m p` alone implies $|g(x) - \eta| \le C |R(p)| \ell^2$ on $B(p, \ell)$."**
   - The 1D counterexample `normalAt_alone_not_rnc_bound` satisfies $g(p) = \eta$ and $\partial g(p) = 0$ with $g_{00}(x) = -(1+x^2)$, $R \equiv 0$, and metric deviation $\ell^2$. This shows that `NormalAt` alone is insufficient. The proof of the RNC bound uses the stronger condition `RiemannNormalAt`, which sets $\partial_{(k}\Gamma^a{}_{ij)}(p) = 0$.
   - The finite-radius RNC curvature bound also uses a third-partial bound $M_3$ on $[p,x]$ and the scale condition $d M_3 \ell \le \alpha R_{\max}$. The separate Hessian estimate uses a uniform second-partial bound on $[p,x]$ with `NormalAt`.
2. **"Deriving $(\ell_P / \ell)^2$ from classical differential geometry or from `MeasuredSpacetime` alone."**
   `MeasuredSpacetime` gives a heat bound for the modeled bit erasure, which yields the energy-budget resolution bound $\ell \ge \hbar c \ln 2 / (2\pi E_{\max})$. Deriving the metric perturbation would require modeling the probe as a gravitational source. The probe error law remains an input in `FlatnessTradeoffInput`.
3. **"Dropping remainders by sending $\ell \to 0$ inside `EntanglementEquilibrium`."**
   `areaDeficitCoefficient d ℓ` vanishes at $\ell = 0$ (`MeasuredSpacetime.ballMeasurer_stationarity_iff_ledger`), and the modeled bit-erasure heat bound diverges as $\ell \to 0^+$ (`bit_cost_tendsto_atTop`). At fixed $\ell > 0$, the residual identity retains both remainders. Stationarity and a uniform remainder bound then give the componentwise estimate.

### 4.2 What remains untried
1. **Deriving `areaRemainder` explicitly from `rnc_metric_taylor_remainder`:** In `FlatnessFloor.lean`, Part (a) proves the coordinate metric bound $|g - \eta| \le C|R|\ell^2$ and Part (b) proves the componentwise Einstein residual bound from an explicit `areaRemainder` field, but the geometric integral computing a geodesic ball's area deficit $\delta A(\ell) = -P(\ell)(G_{ab} u^a u^b + O((|R|^2 + |\nabla^2 R|)\ell^2))$ from the metric expansion has not yet been formalised (it requires the exponential map and geodesic sphere integration on a Lorentzian/Riemannian slice, currently absent from Mathlib).
2. **Self-consistent back-reaction derivation of the $(\ell_P/\ell)^2$ input:** Solving linearized gravity (e.g., Newtonian/Schwarzschild metric perturbation of a localized wavepacket of energy $E = \hbar c / \ell$) inside the `Metric` framework to *derive* `probeError ~ (ℓ_P/ℓ)²` from Einstein's equation + `MeasuredSpacetime` rather than taking it as an input field.
3. **Comparing exponents across measurement models:** Extending `FlatnessTradeoffInput` to general power laws $c_1 (\ell/L)^p + c_2 (\ell_P/\ell)^q$ (covering both the metric-perturbation trade-off $p = q = 2 \implies \ell_* \sim \sqrt{\ell_P L}$ and clock/Salecker–Wigner/Ng–van Dam scalings) and testing how the Einstein residual bound scales in each regime.
4. **Curved-chart Stage 5–6 integration:** Once `second_bianchi_coord` and `div_einstein_coord` (Stages 5–6 of `LORENTZ_CURVATURE_PLAN.md`) are proved across a chart without `NormalAt`, combining them with the finite-resolution Einstein residual bound to track how finite-scale remainders affect the contracted-Bianchi determination of $\Lambda$.
