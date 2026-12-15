# State Formation — Legibility, Reservoir Depletion, and Boom–Bust Cycles

## 1. Thesis

Author's statement of the thesis: tightening the low-dimensional legible layer of a state (including taxation, census, money, and finance) allows larger concentrated output—monuments, cities, standing institutions—in the short run, while drawing down the underlying high-dimensional social complexity faster and driving boom–bust cycles.

Throughout this document and its Lean modules, agents are individuals. A "state" or "elite" is the set of individuals holding extracting roles (assessors, tax collectors, financiers, scribes, armed enforcers), never a collective agent that acts, chooses, or intends.

Methodologically, each claim separates four elements: the **incentive** derived from model primitives before consulting history, the **signature** given by linear recovery times and scalar proxies, the **historical record** scored honestly as epistemic and underdetermined, and **resolvers** naming observations that would discriminate among competing mechanisms.

---

## 2. What Is Proved in Lean

The formalization lives under [`lean/mathlib/Unification/StateFormation/`](../lean/mathlib/Unification/StateFormation/) and is registered in `Unification.lean`:

- [`Unification/StateFormation/Yield.lean`](../lean/mathlib/Unification/StateFormation/Yield.lean)
- [`Unification/StateFormation/Cycles.lean`](../lean/mathlib/Unification/StateFormation/Cycles.lean)
- [`Unification/StateFormation/Signature.lean`](../lean/mathlib/Unification/StateFormation/Signature.lean)

All three modules compile under Lean 4 `v4.36.0` with Mathlib, zero `sorry`, zero `native_decide`, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every mathematical component is classical and credited to its owners (Schaefer 1954; Gordon 1954; Rosenzweig & MacArthur 1963; Rosenzweig 1971; Scheffer et al. 2009); what the modules contribute is a single machine-checked chain from short-run extraction incentives through Hopf destabilization to critical slowing down, paired with explicit scope counterexamples.

### 2.1 Short-run surge vs. long-run sustainable yield (`Yield.lean`)

A scalar complexity reservoir $C \ge 0$ (representing the high-dimensional activity of individuals) regenerates logistically at rate $r C (1 - C / K)$ with $r, K > 0$. Individuals holding extracting roles operate a legible layer of tightness $\tau \ge 0$, drawing flow $Y(\tau, C) = \tau C$ and converting a fraction $\eta > 0$ into concentrated stock $M$ depreciating at rate $\delta > 0$:

$$\frac{dC}{dt} = r C \left(1 - \frac{C}{K}\right) - \tau C, \qquad \frac{dM}{dt} = \eta \tau C - \delta M.$$

Proved theorems:

- **Short-run incentive (`shortRunYield_strictMono`, `shortRunStockDrift_strictMono`):** at any fixed $C > 0$, tightening $\tau$ strictly raises instantaneous extracted flow $\tau C$ and instantaneous concentrated stock growth $\eta \tau C - \delta M$.
- **Monotone reservoir depletion (`netDrift_eq_zero_iff`, `eqReservoir_pos_iff`, `eqReservoir_strictAnti`, `netDrift_neg_of_ge_r`):** for $0 \le \tau < r$, the unique positive equilibrium is $C^*(\tau) = K (1 - \tau / r)$, strictly decreasing in $\tau$. For $\tau \ge r$, net drift is negative at every $C > 0$, so there is no positive equilibrium. The formula gives zero at $r$ and continues to negative values beyond $r$. The physical yield and stock comparisons use $0 \le \tau \le r$.
- **Hump-shaped sustainable yield (`eqYield_eq_quadratic`, `eqYield_le_msy`, `eqYield_eq_msy_iff`, `eqYield_strictMono_below_msy`, `eqYield_strictAnti_above_msy`, `eqStock_strictAnti_above_msy`):**
  $$Y^*(\tau) = \frac{r K}{4} - \frac{K}{r}\left(\tau - \frac{r}{2}\right)^2,$$
  attaining its unique maximum $Y_{\mathrm{MSY}} = r K / 4$ at $\tau_{\mathrm{MSY}} = r / 2$ (where $C^*(\tau_{\mathrm{MSY}}) = K / 2$).
- **Short-run vs. long-run reversal (`shortRun_vs_longRun_reversal`):** starting at equilibrium $C^*(\tau_1)$ with $\tau_{\mathrm{MSY}} \le \tau_1 < \tau_2 < r$, tightening from $\tau_1$ to $\tau_2$ strictly increases short-run output at $C^*(\tau_1)$ while strictly decreasing the new equilibrium reservoir $C^*(\tau_2)$, sustainable yield $Y^*(\tau_2)$, and equilibrium concentrated stock $M^*(\tau_2)$.
- **Mechanized counterexample (`feedback_eqReservoir_lower_bound`, `feedback_eqYield_strictMono`):** if tightening the legible layer raises reservoir regeneration as $r(\tau) = r_0 + \alpha \tau$ with $r_0 > 0$, $K > 0$ and $\alpha > 1$, then $C^*(\tau) > K (1 - 1 / \alpha) > 0$ for all $\tau \ge 0$ and sustainable yield rises strictly on this interval.

### 2.2 Consumer–resource instability and Hopf threshold (`Cycles.lean`)

When extracted flow supports a dynamic cohort $E \ge 0$ of individuals holding extracting roles whose per-capita extraction saturates at high reservoir density (Holling Type II handling time $b > 0$, conversion efficiency $e > 0$, attrition $m > 0$, saturation viability $m b < e$):

$$\frac{dC}{dt} = r C \left(1 - \frac{C}{K}\right) - \frac{\tau C}{1 + \tau b C} E, \qquad \frac{dE}{dt} = E \left(e \frac{\tau C}{1 + \tau b C} - m\right).$$

Proved theorems:

- **Unique interior equilibrium (`interior_equilibrium_unique`, `eqC_lt_K_iff`, `eqE_pos_iff`, `eqC_strictAnti`, `eqC_at_tauStar_lt_half_K`):** above $\tau_{\min} = m / (K (e - m b))$, there is a unique positive equilibrium $(C^*(\tau), E^*(\tau))$ with $C^*(\tau) = m / (\tau (e - m b))$ strictly decreasing in $\tau$.
- **Exact Jacobian and Hopf conditions (`hasDerivAt_dCdt_C`, `hasDerivAt_dCdt_E`, `hasDerivAt_dEdt_C`, `hasDerivAt_dEdt_E`, `rosenzweigMacArthur_hopfConditions`):**
  $$\operatorname{tr} J(\tau) = \frac{r m b}{e}\left(1 - \frac{\tau^*}{\tau}\right), \qquad \det J(\tau) = \frac{r m (e - m b)}{e}\left(1 - \frac{\tau_{\min}}{\tau}\right),$$
  with $\tau^* = (e + m b) / (b K (e - m b)) > \tau_{\min}$, $\operatorname{tr} J(\tau^*) = 0$, $\det J(\tau^*) > 0$, and positive transversality derivative $\frac{d}{d\tau}\operatorname{tr} J(\tau^*) = r m b / (e \tau^*) > 0$.
- **Paradox-of-enrichment duality (`enrichment_duality`):** the sign of $\operatorname{tr} J(\tau)$ depends on $(\tau, K)$ only through $\tau K$, matching Rosenzweig's (1971) paradox of enrichment.
- **Named Hopf bifurcation hypothesis (`HopfBifurcationTheorem`, `boomBust_above_tauStar`):** periodic-orbit emergence for $\tau \in (\tau^*, \tau^* + \varepsilon)$ is stated as an explicit named hypothesis (since Mathlib `v4.36.0` does not yet formalize the planar Hopf bifurcation theorem) and derived from `rosenzweigMacArthur_hopfConditions`.
- **Discrete-time lag shift (`discMap_fixed`, `tauMin_lt_tauStarDisc`, `tauStarDisc_lt_tauStar`, `discJacDet_sign_change`, `disc_jury_first`, `tauStarDisc_tendsto_tauStar`):** for $\Delta t > 0$, the discrete Jacobian determinant crosses one at $\tau^*_{\mathrm{disc}}(\Delta t) \in (\tau_{\min}, \tau^*)$. This crossing tends to $\tau^*$ as $\Delta t \to 0$. Locating the onset of instability requires additional discrete stability conditions.
- **Mechanized counterexample (`unsaturating_trace_neg`):** without saturation ($b = 0$), $\operatorname{tr} J(\tau) < 0$ for all $\tau > 0$—tightening $\tau$ depresses $C^*$ smoothly with no Hopf instability.

### 2.3 Critical slowing down and scalar proxies (`Signature.lean`)

Proved theorems:

- **Exact planar eigenvalues (`eigPlus_charpoly`, `eigMinus_charpoly`, `eig_sum`, `eig_prod`, `max_re_eq_leadingRealPart`, `leadingRealPart_neg`).**
- **Damped-oscillatory approach window (`oscillatory_window_below_tauStar`, `monotone_slowing_near_tauStar`):** inside $(\tau^* - \delta, \tau^*)$, tightening $\tau$ strictly decreases return rate $\kappa(\tau) = -\operatorname{Re}\lambda_{\mathrm{lead}}(\tau)$ and strictly increases recovery time $1 / \kappa(\tau)$.
- **Critical slowing down (`leadingRe_tendsto_zero`, `returnRate_tendsto_zero`, `recoveryTime_tendsto_atTop`, `dampingTime_identity`, `dampingTime_tendsto_atTop`):** as $\tau \to (\tau^*)^-$, $\kappa(\tau) \to 0^+$ and the recovery time diverges to $+\infty$. For $\tau_{\min}<\tau<\tau^*$ the exponential identity holds for all $\theta>0$, with forward decay time $-\log(\theta)/\kappa$ for $0<\theta<1$.
- **Scalar AR(1) proxies (`lag1Autocorr_mem_Ioo`, `lag1Autocorr_tendsto_one`, `varAmplification_tendsto_atTop`):** at fixed sampling interval $\Delta t > 0$, lag-1 perturbation multiplier $\rho(\tau) = \exp(-\kappa(\tau)\Delta t) \to 1^-$ and variance proxy $1 / (1 - \rho(\tau)^2) \to +\infty$. The statistical interpretation assumes a stationary scalar AR(1) process with independent unit-variance innovations. Lean proves only the formula limits. Observed oscillatory correlations may include a cosine factor.
- **Combined chain (`stateFormation_chain`):** combines the reversal for $\tau_{\mathrm{MSY}} \le \tau_1 < \tau_2 < r$, continuous linear stability for $\tau_{\min}<\tau<\tau^*$ and instability for $\tau>\tau^*$, the earlier discrete determinant crossing and the scalar limits.

For numerical sweeps, supercritical Hopf coefficient verification, and finite-sample critical-slowing detectability tests, see [`docs/STATE_FORMATION_SIM.md`](STATE_FORMATION_SIM.md) and [`rust/state-formation/CROSS_CHECK_REPORT.md`](../rust/state-formation/CROSS_CHECK_REPORT.md).

---

## 3. High-Dimensional Reading (CONJECTURE)

Everything in Section 2 is proved for a low-dimensional ODE/difference system with scalar reservoir $C$ and extracting cohort $E$. The mapping from high-dimensional social coordination to that scalar system is explicitly **CONJECTURE**:

> **CONJECTURE (Legibility as low-dimensional readout of a high-dimensional reservoir).**
> Let $x(t)$ be the high-dimensional relational state of individuals—local craft, customary mutual obligations, informal risk-sharing, ecological know-how, and locally adapted coordination webs. A fiscal-administrative apparatus operated by individuals in extracting roles imposes a lossy low-dimensional readout $\Pi : x \mapsto \Pi x$ (cadastral surveys, censuses, standardized taxes, coinage, debt contracts; Scott 1998). Tightening $\Pi$ raises the fraction of activity converted into durable, appropriable surplus while eroding the coherent relational web's capacity to regenerate, behaving dynamically like raising $\tau$ toward and past $\tau^*$.

Low-dimensional legible layers are dual-use: in coordination regimes (corresponding to $\tau < \tau_{\mathrm{MSY}}$, or positive legibility feedback $r(\tau)$ in `Yield.feedback_eqYield_strictMono`), shared codes and standards can lower conflict and expand productive capacity; extraction becomes destabilizing when $\tau$ is tightened past $\tau_{\mathrm{MSY}}$ and $\tau^*$ without returning value to $C$.

---

## 4. Per-Claim Ledger: Theorem, Counterexample, Signature

| Claim | When it is a theorem | Counterexample (breaks the claim) | Candidate observations |
|---|---|---|---|
| **1. Tightening $\tau$ raises short-run concentrated output but past $\tau_{\mathrm{MSY}}$ lowers long-run yield and $C^*$** | Logistic regeneration with $r, K$ independent of $\tau$, linear draw $\tau C$, and $\tau_{\mathrm{MSY}} \le \tau_1 < \tau_2 < r$ (`Yield.shortRun_vs_longRun_reversal`). | **Positive legibility feedback (`Yield.feedback_eqYield_strictMono`):** if $r(\tau) = r_0 + \alpha \tau$ with $r_0 > 0$, $K > 0$ and $\alpha > 1$, $C^*(\tau) > K(1 - 1/\alpha) > 0$ and sustainable yield rises strictly for $\tau \ge 0$. | Compare short-run extraction with subsequent yield per unit of administrative effort. |
| **2. The continuous linearization loses stability at $\tau^*$** | For saturating extraction with $b > 0$ and $e > m b$, the interior equilibrium is linearly stable for $\tau_{\min} < \tau < \tau^*$ and unstable for $\tau > \tau^*$. Periodic orbits require the additional `HopfBifurcationTheorem` premise. For $\Delta t > 0$ the discrete determinant crosses one earlier (`tauStarDisc_lt_tauStar`). | **(i) Unsaturating extraction (`Cycles.unsaturating_trace_neg`):** at $b = 0$, $\operatorname{tr} J(\tau) < 0$ for all $\tau > 0$. **(ii) Strong self-damping $-c E^2$ or a protected refuge** changes the dynamics. | Multi-generational oscillations in concentrated output, population, and extracting-cohort size with phase lag (reservoir depletion leading cohort contraction). |
| **3. Linear recovery time diverges as $\tau \to (\tau^*)^-$** | Linear recovery and scalar proxy limits as $\tau \to (\tau^*)^-$ (`Signature.returnRate_tendsto_zero`, `recoveryTime_tendsto_atTop`, `lag1Autocorr_tendsto_one`, `varAmplification_tendsto_atTop`). | **(i) Abrupt parameter jump or large exogenous shock** knocking the state across a basin boundary. **(ii) Coarse/uneven sampling or secular non-stationary drift** masking $\kappa(\tau)$. | Longer recovery after perturbations. Rising correlation and variance are candidate observations under the scalar noise assumptions. |

---

## 5. Historical Cases (Hypotheses; Epistemic Status: Underdetermined)

Historical collapses are treated strictly as **hypotheses**, never as confirmations of the ODE. Every historical archive is a lossy, preservation-filtered projection of a vanished high-dimensional social state; multiple mechanisms (exogenous climate shocks, epidemic disease, trade disruption, internal demographic-structural cycles, or over-tightening extraction) leave overlapping coarse traces.

- **Easter Island (Rapa Nui):** *Underdetermined (leaning against a pre-contact endogenous bust in recent chronometric work).* Brander & Taylor (1998) modeled a renewable-resource boom–bust, whereas later chronometric hygiene and Bayesian *ahu* tempo modeling (Hunt & Lipo 2006; DiNapoli et al. 2020) support sustained construction past 1722 contact. Continuous annual pre-contact productivity series do not exist.
- **Classic Maya (Southern Lowlands, ~250–1000 CE):** *Underdetermined.* Sub-annual speleothem rainfall records paired with Long Count inscriptions (Kennett et al. 2012) show wet expansion followed by drying and severe droughts, but inscriptions track only the legible dynastic readout rather than underlying commoner/agro-ecological capacity $C$.
- **Agrarian Secular Cycles (Turchin & Nefedov 2009):** *Underdetermined.* Multi-century European annual grain-price, wage, and parish-register series provide the sharpest available testbed for pre-registered post-harvest-shock recovery tests, but separating endogenous slowing from plague pandemics, climatic cooling, and secular trends remains statistically delicate.
- **Late Bronze Age Collapse (~1200–1150 BCE):** *Underdetermined.* Linear B archives survive largely because terminal destruction fires baked a single final year's records, preventing multi-decade resilience measurement ahead of the 1198–1196 BCE Anatolian drought (Cline 2014; Manning et al. 2023).
- **Closest empirical benchmarks with high-resolution proxies:** Pre-Hispanic Ancestral Pueblo annual tree-ring construction series (Scheffer et al. 2021) and European Neolithic summed calibrated radiocarbon densities (Downey, Haas & Shennan 2016) illustrate operational critical-slowing tests along with their proxy-attribution and calibration caveats.

---

## 6. References

- J. A. Brander & M. S. Taylor (1998), *Am. Econ. Rev.* **88**(1), 119–138.
- E. H. Cline (2014), *1177 B.C.: The Year Civilization Collapsed*, Princeton University Press.
- R. J. DiNapoli, T. M. Rieth, C. P. Lipo & T. L. Hunt (2020), *J. Archaeol. Sci.* **116**, 105094.
- S. S. Downey, W. R. Haas Jr. & S. J. Shennan (2016), *PNAS* **113**(35), 9751–9756.
- H. S. Gordon (1954), *J. Polit. Econ.* **62**(2), 124–142.
- T. L. Hunt & C. P. Lipo (2006), *Science* **311**(5767), 1603–1606.
- D. J. Kennett et al. (2012), *Science* **338**(6108), 788–791.
- S. W. Manning, C. Kocik, B. Lorentzen & J. P. Sparks (2023), *Nature* **614**, 719–724.
- M. L. Rosenzweig (1971), *Science* **171**(3969), 385–387, DOI `10.1126/science.171.3969.385`.
- M. L. Rosenzweig & R. H. MacArthur (1963), *Am. Nat.* **97**(895), 209–223, DOI `10.1086/282272`.
- M. B. Schaefer (1954), *Bull. Inter-Am. Trop. Tuna Comm.* **1**(2), 27–56.
- M. Scheffer et al. (2009), *Nature* **461**(7260), 53–59, DOI `10.1038/nature08227`.
- M. Scheffer et al. (2021), *PNAS* **118**(18), e2024397118, DOI `10.1073/pnas.2024397118`.
- J. C. Scott (1998), *Seeing Like a State*, Yale University Press.
- J. A. Tainter (1988), *The Collapse of Complex Societies*, Cambridge University Press.
- P. Turchin & S. A. Nefedov (2009), *Secular Cycles*, Princeton University Press.
