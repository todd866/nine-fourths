# Flagellar and Ciliary Molecular Motors

This document specifies the **Motors** layer of the cell-biology formalisation (`lean/mathlib/Unification/CellBio/Motors/`), paired with the standalone Rust auditor `rust/motor-check/`.

All Lean modules under `Unification.CellBio.Motors` belong to **Tier A** (standard biophysics, statistical mechanics, and chemical kinetics, upstreamable, free of nine-fourths programme ontology). The single **Tier B** reading (hook-length termination as a measurement cut) lives in Section 6 below as an explicit `THESIS` rather than inside the Lean formalisation.

Every Lean theorem is proved with zero `sorry`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Architecture and Reuse

| Module | Tier | Reused modules | Core mathematical content |
| --- | --- | --- | --- |
| `Unification.CellBio.Motors.Energetics` | A | `Unification.Landauer`, `Unification.GibbsClausius` | Second Law efficiency bound, stall-torque equality, and implied stoichiometry lower bounds for ion-driven bacterial flagellar motors and ATP-driven archaella |
| `Unification.CellBio.Motors.TorqueSpeed` | A | Mathlib calculus & `Real.sqrt` | Two-step stator mechanochemical cycle, exact torque–speed inversion, two-regime plateau/kinetic-fall separation, closed-form knee speed, and power maximum |
| `Unification.CellBio.Motors.StatorRecruitment` | A | `Unification.Spine.MarkovChain` | Load-dependent catch-bond stator adsorption, high-load saturation, and slip-bond contrast |
| `Unification.CellBio.Motors.ConformationalSpread` | A | `Unification.WriteFluctuation` (`gibbs`), `Unification.GibbsClausius`, `ZMod N` ring geometry | Exact `2^N`-state C-ring Boltzmann switch, domain-wall threshold for coherent switching, exact fluctuation–dissipation Hill slope, and strict monotonicity of the 1D periodic Ising susceptibility in `N` and `J` |
| `Unification.CellBio.Motors.KineticCycle` | A | Mathlib `SimpleGraph` | Finite reversible kinetic state diagrams, Wegscheider/Haldane cycle closure, Kolmogorov sufficiency, Schnakenberg entropy production, no-perpetual-motor theorem, and unicyclic stator current sign law |
| `Unification.CellBio.Motors.HookRuler` | A | Mathlib `tsum` / geometric series | FliK stochastic molecular ruler, ruler-length lower bound, stochastic dominance, exact mean and variance, and narrowing with ruler stiffness |
| `Unification.CellBio.Motors.CiliaHopf` | A | Mathlib `HasDerivAt` | Reduced two-variable dynein sliding-control oscillator, exact Jacobian, algebraic and transversality Hopf conditions at critical motor activity, named Hopf premise, and static-buckling counterexample |
| `Unification.CellBio.Motors.Cooption` | A | Mathlib `Relation.ReflTransGen` | Stepwise co-option reachability on subset assembly graphs and unreachability when only `∅` and the full set are viable |
| `Unification.CellBio.Motors` | A | All submodules above | Aggregator module |

---

## 2. Bacterial Flagellar Motor Energetics and Archaellum Contrast (Tier A)

### Ion-driven bacterial flagellar motor

A rotary motor executing one full $2\pi$-radian steady-state revolution (`RotaryMotorCycle`) returns to its initial conformational distribution (`proc.final = proc.initial`) while converting input free energy $E_{\text{in}}$ into mechanical work $W = 2\pi\tau$ and bath heat $Q = E_{\text{in}} - 2\pi\tau$. Applying `Unification.Landauer.heat_ge_of_second_law` (with non-vacuous Gibbs witnesses built via `Unification.GibbsClausius` and `Unification.Landauer.second_law_of_heat_ge_entropy_drop`) establishes:

- **Efficiency bound (`IonMotorCycle.efficiency_bound`):** for $n$ coupling ions of charge $q > 0$ crossing transmembrane ion-motive force $\Delta p > 0$,
  $$\tau \cdot 2\pi \le n \cdot q \cdot \Delta p, \qquad \eta = \frac{2\pi\tau}{n q \Delta p} \le 1.$$
- **Stall torque (`IonMotorCycle.stallTorque_eq_iff`):** $\tau = n q \Delta p / (2\pi)$ holds if and only if heat dissipation vanishes ($Q = 0$, reversible stall limit).
- **Computable stoichiometry lower bound (`minIonsPerRev`, `IonMotorCycle.minIonsPerRev_le`):**
  $$n_{\min}(\tau, \Delta p, q) = \frac{2\pi\tau}{q \Delta p} \le n.$$

Biologically, this audits published torque and ion-motive force measurements directly (cf. Meister, Lowe & Berg 1987; Berry & Berg 1997; Berg 2003; Gabel & Berg 2003; Lo et al. 2007).

### Archaellum contrast (ATP-driven)

Although the archaeal archaellum resembles bacterial flagella at the filament level, it is structurally homologous to bacterial type IV pili and is powered directly by cytoplasmic **ATP hydrolysis** rather than an electrochemical ion gradient (Albers & Jarrell 2015; Kinosita et al. 2016). Specialising the same periodic rotary framework (`AtpMotorCycle`) to $E_{\text{in}} = n_{\text{ATP}} \Delta G_{\text{ATP}}$ gives:

- **ATP efficiency bound (`AtpMotorCycle.efficiency_bound`):** $\tau \cdot 2\pi \le n_{\text{ATP}} \Delta G_{\text{ATP}}$.
- **ATP stoichiometry lower bound (`minAtpPerRev`, `AtpMotorCycle.minAtpPerRev_le`):** $n_{\text{ATP}} \ge 2\pi\tau / \Delta G_{\text{ATP}}$.

**Observation on archaellum abstract arithmetic (Kinosita et al. 2016, PMID 27564999):**
Taking the open abstract parameters for *Halobacterium salinarum* ($\tau = 50\text{ pN}\cdot\text{nm}$, $\Delta G_{\text{ATP}} = 80\text{ pN}\cdot\text{nm}$, $n_{\text{ATP}} \in \{6, 10\}$ from $60^\circ$ or $36^\circ$ steps) gives $n_{\min} = 2\pi \times 50 / 80 \approx 3.93\text{ ATP/rev}$, so both 6 and 10 ATP/rev satisfy the Second Law. Under the full-revolution mechanical work definition $W = 2\pi\tau$, efficiency is $\eta = 2\pi\tau / (n_{\text{ATP}} \Delta G_{\text{ATP}}) \approx 39.3\%$ ($n = 10$) to $65.4\%$ ($n = 6$). Numerically, the abstract's $\sim 6\text{–}10\%$ figure matches the dimensionless ratio $\tau / (n_{\text{ATP}} \Delta G_{\text{ATP}}) = 6.25\%\text{–}10.42\%$ (i.e., without the $2\pi$ radians-per-revolution factor, rather than a different step angle or torque). This is an observation about the abstract arithmetic only: the paper body may define efficiency under a different convention, so we do not assert that the published figure is wrong.

---

## 3. Torque–Speed Curve (Tier A)

In `StatorCycle`, each mechanochemical step of angle $\delta > 0$ driven by free energy $\Delta\mu = \tau_{\text{stall}}\delta$ consists of a load-independent chemical/ion-translocation waiting time $1/k_c$ in series with a load-dependent overdamped mechanical powerstroke time $\gamma\delta / (\tau_{\text{stall}} - \tau)$:
$$t_{\text{step}}(\tau) = \frac{1}{k_c} + \frac{\gamma\delta}{\tau_{\text{stall}} - \tau}, \qquad \tau(\omega) = \tau_{\text{stall}} - \frac{\gamma\omega_c\omega}{\omega_c - \omega}, \qquad \omega_c = \delta k_c.$$

Proved in the model (`TorqueSpeed.lean`; cf. Chen & Berg 2000; Berry & Berg 1999; Berg 2003; Sowa et al. 2005):
- Exact inversion between `speed` and `torque` (`torque_speed_inverse`, `speed_torque_inverse`).
- At $\omega = 0$, torque equals the thermodynamic ceiling $\tau_{\text{stall}} = \Delta\mu/\delta$ (`torque_zero`); at $\tau = 0$, speed reaches $\omega_{\max} = \omega_c\tau_{\text{stall}} / (\tau_{\text{stall}} + \gamma\omega_c) < \omega_c$ (`torque_at_maxSpeed`, `maxSpeed_lt_kineticCeiling`), set by the kinetic rate limit $k_c$.
- Closed-form knee speed
  $$\omega_{\text{knee}} = \omega_c \left(1 - \sqrt{\frac{\gamma\omega_c}{\tau_{\text{stall}} + \gamma\omega_c}}\right) \in (\omega_{\max}/2, \omega_{\max})$$
  uniquely separates the low-speed plateau ($|d\tau/d\omega| < \tau_{\text{stall}}/\omega_{\max}$) from the high-speed kinetic drop ($|d\tau/d\omega| > \tau_{\text{stall}}/\omega_{\max}$) (`two_regime_knee`), and is also the unique strict global maximum of mechanical power $P(\omega) = \omega\tau(\omega)$ (`power_le_at_knee`, `power_lt_at_knee_of_ne`).

---

## 4. Stator Recruitment (Tier A)

The flagellar motor dynamically recruits up to $N_{\max}$ stator units (at least 11 in *E. coli*, Reid et al. 2006) in response to viscous load (Lele, Hosu & Berg 2013; Tipping et al. 2013; Nord et al. 2017). Modelling each docking site as a two-state Markov chain (`Unification.Spine.MarkovChain.twoState_stationary_unique`) with constant arrival rate $k_{\text{on}} > 0$ and load-dependent dissociation rate $k_{\text{off}}(L) > 0$:

- Under any catch-bond law (`StrictAnti kOff`), equilibrium bound stator count $N_{\text{eq}}(L) = N_{\max} k_{\text{on}} / (k_{\text{on}} + k_{\text{off}}(L))$ and high-load torque $\tau_{\text{eq}}(L) = \tau_1 N_{\text{eq}}(L)$ are strictly increasing in load $L$ (`eqStators_strictMono_of_catchBond`, `eqTorque_strictMono_of_catchBond`).
- Under the exponential Bell catch bond $k_{\text{off}}(L) = k_{\text{off},0} e^{-\alpha L}$ ($\alpha > 0$), $N_{\text{eq}}(L) \to N_{\max}$ as $L \to \infty$ (`BellCatchBond.eqStators_tendsto_max`).
- Conversely, under a slip bond $k_{\text{off}}(L) = k_{\text{off},0} e^{+\alpha L}$, bound stator count strictly decreases with load and vanishes as $L \to \infty$ (`slipBond_eqStators_strictAnti`, `slipBond_eqStators_tendsto_zero`).

---

## 5. CW/CCW Switch as Conformational Spread (Tier A)

The C-ring switch complex (`N` two-state protomers on `ZMod N`, $N \approx 34$ FliM subunits in *E. coli*) exhibits an effective Hill coefficient near 10 in response to CheY-P (Cluzel, Surette & Leibler 2000) explained by nearest-neighbour conformational spread (Duke, Le Novère & Bray 2001; Bai et al. 2010). Using the exact $2^N$-state Boltzmann distribution (`Unification.WriteFluctuation.gibbs`) for $\beta H(\sigma) = -J \sum_i s(\sigma_i) s(\sigma_{i+1}) - h \sum_i s(\sigma_i)$:

- **Topological domain-wall floor (`domainWalls_ge_two_of_mixed`):** every mixed configuration on `ZMod N` carries at least 2 domain walls, paying at least $4J$ in coupling energy above `allCW` and `allCCW`.
- **Coherent switching (`coherentProb_gt_of_coupling_gt`, `coherentProb_gt_half_above_threshold`):** at midpoint $h = 0$, $P(\text{coherent}) > 1 - \varepsilon$ whenever $J > ((N - 1)\ln 2 + \ln((1 - \varepsilon)/\varepsilon)) / 4$ (in particular $P(\text{coherent}) > 1/2$ for $J > (N - 1)\ln 2 / 4$).
- **Exact fluctuation–dissipation Hill slope (`hasDerivAt_meanCWFraction_zero`, `boltzmannHill_bounds`):** $2 \left.\frac{d}{dh}\langle f_{\text{CW}}\rangle\right|_{h=0} = \langle M^2 \rangle_{h=0} / N \in [N \cdot P(\text{coherent}), N]$.
- **Closed-form susceptibility rising separately with $N$ and with $J$ (`isingRingHill_strictMono_N`, `isingRingHill_strictMono_J`, `isingRingHill_bounds`):** $\chi_N(J) = \frac{1 + \tanh J}{1 - \tanh J}\frac{1 - (\tanh J)^N}{1 + (\tanh J)^N}$ equals $1$ at $J = 0$, lies strictly in $(1, N)$ for $N \ge 2, J > 0$, and is strictly increasing separately in $N$ and in $J$. Its identification with `boltzmannHill` is not yet proved in Lean and is cross-checked numerically against exact $2^N$ Boltzmann summation in `rust/motor-check` for $N \le 10$ to $< 10^{-11}$.
- **CheY-P field (`cheYField_strictMono`):** for $0 < K_{\text{CW}} < K_{\text{CCW}}$, the biasing field $h(c)$ is strictly increasing in CheY-P concentration $c \ge 0$.

---

## 6. Kinetic-Cycle Closure and No Perpetual Motor (Tier A)

In `KineticCycle.lean`, a stator mechanochemical cycle is represented as a finite reversible kinetic state diagram `MotorStateDiagram State` with microreversibility $k_{ij} > 0 \iff k_{ji} > 0$ (Schnakenberg 1976):

- **Wegscheider/Haldane necessity (`wegscheider_of_detailedBalanced`):** detailed balance implies equal forward and backward rate products (`forwardProd w = backwardProd w`) and zero cycle affinity (`cycleAffinity w = 0`) on every closed walk.
- **Kolmogorov sufficiency (`exists_detailedBalanced_of_cycleClosed`):** cycle closure on a connected finite reversible diagram guarantees existence of a strictly positive detailed-balanced distribution.
- **No perpetual motor (`zero_net_flux_of_cycleClosed`):** via nonnegativity and zero-locus characterization of Schnakenberg entropy production (`entropyProduction_nonneg`, `entropyProduction_eq_zero_iff`), every positive steady state of a cycle-closed (zero-driving-force) motor has zero net current on every transition (`edgeFlux d π i j = 0`), forbidding perpetual rotation.
- **Unicyclic stator sign law (`UnicyclicStator.ringCurrent_sign`):** for an $m$-state ($m \ge 3$) stator ring, steady-state net current $J$ has the exact sign of cycle affinity $\mathcal{A} = \sum_i \ln(k_i^+/k_i^-)$.

The Rust checker `rust/motor-check` ingests state-diagram JSON files, extracts a fundamental cycle basis automatically (or audits explicit cycles), computes each cycle affinity in $k_B T$, and reports microreversibility or Wegscheider violations.

---

## 7. Hook-Length Control as a Measurement (Tier A theorem; Tier B reading in docs only)

During *Salmonella* / *E. coli* flagellar assembly, the hook grows to a narrowly controlled physiological length ($55\text{ nm}$ in *Salmonella enterica*, Erhardt et al. 2011) before FliK triggers the FlhB export-specificity switch from hook subunits to filament subunits (Moriya et al. 2006; Erhardt et al. 2011).

- **Tier A (`HookRuler.lean`, `PROVED` in the stochastic ruler model):**
  - Any `StochasticRuler` with zero switching hazard below $L_R$ has survival $S(k) = 1$ for $k \le L_R$ and zero termination probability for $k < L_R$ (`survival_eq_one_of_le`, `termProb_eq_zero_of_lt`), with higher post-threshold hazard strictly lowering the survival tail (`survival_lt_of_hazard_lt`).
  - For the constant-stiffness `StiffRuler` ($s \in (0, 1]$), exact normalization (`tsum_shifted_prob_eq_one`), mean $\mathbb{E}[L] = L_R + (1 - s)/s \ge L_R$ (`tsum_meanLength`, `rulerLen_le_meanLength`), variance $\operatorname{Var}(L) = (1 - s)/s^2$ (`variance_eq_second_sub_mean_sq`), strict variance narrowing with ruler stiffness (`varianceLength_strictAnti`), deterministic limit at $s = 1$ (`varianceLength_at_one`), and strict tail narrowing (`tailProb_strictAnti`).
- **Tier B reading (`THESIS`, docs only — not formalised in Tier A Lean):**
  The FliK/FlhB specificity switch acts as a **measurement cut** converting a continuous (or finely graded) physical length into a discrete irreversible export-state decision (hook vs. filament). Because ruler engagement is mediated by stochastic FliK secretion pulses rather than continuous closed-loop inspection, finite ruler stiffness bounds the resolution of that cut by $\operatorname{Var}(L) = (1 - s)/s^2$.

---

## 8. Eukaryotic Cilia: Dynein Sliding-Control Hopf Instability (Tier A)

In `CiliaHopf.lean`, a reduced two-variable axonemal sliding-control oscillator (`DyneinOscillator`) couples inter-doublet sliding displacement $x$ against passive elasticity $K$, viscous drag $\gamma$, and cubic stiffening $\beta$ to a delayed motor recovery force $f$ relaxing on timescale $\tau_0$ with coupling $c$ (cf. Camalet, Jülicher & Prost 1999):
$$\dot{x} = \frac{(A - K)x - f - \beta x^3}{\gamma}, \qquad \dot{f} = \frac{c x - f}{\tau_0}, \qquad \gamma < c\tau_0.$$

- **Unique quiescent equilibrium (`quiescent_eq_unique`):** $(0, 0)$ is the unique stationary point for all $A < K + c$.
- **Exact Jacobian & Hopf conditions (`dyneinOscillator_hopfConditions`):** at critical dynein activity $A_c = K + \gamma/\tau_0 < K + c$, $\operatorname{tr} J(A_c) = 0$, $\det J(A_c) = (c\tau_0 - \gamma)/(\gamma\tau_0^2) > 0$ (critical beat frequency $\omega_c = \sqrt{\det J(A_c)} > 0$), transversality $(d/dA)\operatorname{tr} J(A_c) = 1/\gamma > 0$, stability for $A < A_c$, and instability for $A_c < A < K + c$.
- **Named Hopf bifurcation premise (`HopfBifurcationTheorem`, `beating_above_critActivity`):** conditional on the planar supercritical Poincaré–Andronov–Hopf theorem, periodic beating bifurcates for $A \in (A_c, A_c + \varepsilon)$.
- **Scope counterexample (`static_buckling_when_no_delayed_recovery`):** when $c\tau_0 \le \gamma$, $\det J$ vanishes at $A = K + c$ while $\operatorname{tr} J \le 0$ (static buckling precedes oscillation).

---

## 9. Stepwise Co-Option Reachability (Tier A, Optional)

In `Cooption.lean`, assembly of an $n$-part machine (`Finset (Fin n)`) by single-part additions restricted to viable subsets models co-option / exaptation (cf. Pallen & Matzke 2006):
- `cooption_reachable_of_chain` and `cooption_reachable_all_parts_of_order` prove that `Finset.univ` is reachable from `∅` via single-part viable steps whenever an ordering's prefixes each carry *some* selected function, even if the target all-parts function vanishes on every proper subset.
- `not_reachable_if_only_targetFn` proves unreachability when $n \ge 2$ and no intermediate subset is viable.
- `t3ss_flagellum_witness` illustrates a 3-part export-core $\to$ hook $\to$ filament chain (`ILLUSTRATION`).

---

## 10. Statement-Fidelity Register (F1–F9)

| Claim | Lean declaration | Tier | Status | Notes / Premises |
| --- | --- | --- | --- | --- |
| Ion-driven rotary motor Second Law bound $\tau \cdot 2\pi \le n q \Delta p$ | `IonMotorCycle.efficiency_bound` | A | `PROVED` | Periodic revolution via `Landauer.heat_ge_of_second_law` |
| Stall torque as zero-dissipation equality | `IonMotorCycle.stallTorque_eq_iff` | A | `PROVED` | Exact equivalence $\tau = \tau_{\text{stall}} \iff Q = 0$ |
| Implied ion stoichiometry lower bound $n_{\min} \le n$ | `IonMotorCycle.minIonsPerRev_le` | A | `PROVED` | Audited in `rust/motor-check` |
| Archaellum ATP efficiency & stoichiometry bounds | `AtpMotorCycle.efficiency_bound`, `AtpMotorCycle.minAtpPerRev_le` | A | `PROVED` | Analogous ATP-driven rotary cycle |
| Two-regime torque–speed plateau, kinetic drop, closed-form knee, and power max | `StatorCycle.two_regime_knee`, `StatorCycle.power_le_at_knee`, `StatorCycle.power_lt_at_knee_of_ne` | A | `PROVED` | Proved in `StatorCycle` model (cf. Chen & Berg 2000) |
| Catch-bond stator recruitment monotone in load & saturating; slip-bond decreases | `StatorAdsorption.eqStators_strictMono_of_catchBond`, `BellCatchBond.eqStators_tendsto_max`, `slipBond_eqStators_strictAnti` | A | `PROVED` | Reuses `Spine.MarkovChain.twoState_stationary_unique` |
| C-ring coherent switching above coupling threshold | `coherentProb_gt_of_coupling_gt`, `coherentProb_gt_half_above_threshold` | A | `PROVED` | Exact $2^N$-state `WriteFluctuation.gibbs` distribution |
| C-ring fluctuation–dissipation Hill slope bounds & closed-form $\chi_N(J)$ monotonicity in $N$ and $J$ separately | `hasDerivAt_meanCWFraction_zero`, `boltzmannHill_bounds`, `isingRingHill_strictMono_N`, `isingRingHill_strictMono_J` | A | `PROVED` | Exact $2^N$ derivative identity and bounds for `boltzmannHill`; separate monotonicity in $N$ and $J$ for closed-form `isingRingHill` |
| Identification `isingRingHill N J = boltzmannHill N J` | *(numerical check in `rust/motor-check`, $N \le 10$)* | A | `NUMERICAL CHECK` | Cross-checked to $< 10^{-11}$ for $N \in \{2, 4, 6, 8, 10\}$; equality not yet proved in Lean |
| Wegscheider/Haldane necessity & Kolmogorov sufficiency | `MotorStateDiagram.wegscheider_of_detailedBalanced`, `MotorStateDiagram.exists_detailedBalanced_of_cycleClosed` | A | `PROVED` | General finite reversible kinetic state diagrams |
| No perpetual motor at zero driving force & unicyclic current sign law | `MotorStateDiagram.zero_net_flux_of_cycleClosed`, `UnicyclicStator.ringCurrent_sign` | A | `PROVED` | Via Schnakenberg entropy production |
| Hook length bounded below by ruler length and narrows with stiffness | `StochasticRuler.termProb_eq_zero_of_lt`, `StiffRuler.rulerLen_le_meanLength`, `StiffRuler.varianceLength_strictAnti`, `StiffRuler.tailProb_strictAnti` | A | `PROVED` | Proved in discrete stochastic ruler model |
| Hook switch as measurement cut (continuous length $\to$ discrete export decision) | *(docs only)* | B | `THESIS` | Conceptual reading outside Tier-A Lean |
| Dynein sliding-control Hopf algebraic & transversality conditions at $A_c$ | `DyneinOscillator.dyneinOscillator_hopfConditions` | A | `PROVED` | Proved in 2-variable `DyneinOscillator` (cf. Camalet, Jülicher & Prost 1999) |
| Periodic ciliary beating above $A_c$ | `DyneinOscillator.beating_above_critActivity` | A | `CONDITIONAL` | Premise: `DyneinOscillator.HopfBifurcationTheorem` |
| Static buckling without delayed recovery | `static_buckling_when_no_delayed_recovery` | A | `PROVED` | Scope counterexample ($c\tau_0 \le \gamma$) |
| Stepwise co-option reachability & unreachability when only $\emptyset$ and the full set are viable | `cooption_reachable_all_parts_of_order`, `not_reachable_if_only_targetFn` | A | `PROVED` | Graph reachability on `Finset (Fin n)` (cf. Pallen & Matzke 2006) |
| 3-part T3SS $\to$ hook $\to$ filament assembly witness | `t3ss_flagellum_witness` | A | `ILLUSTRATION` | Concrete 3-part instantiation |

---

## 11. Verified References (All DOIs Verified on `api.crossref.org`)

- Albers, S.-V. & Jarrell, K. F. (2015). The archaellum: how archaea swim. *Front. Microbiol.* 6:23. DOI: `10.3389/fmicb.2015.00023`.
- Bai, F., Branch, R. W., Nicolau, D. V., Pilizota, T., Steel, B. C., Maini, P. K. & Berry, R. M. (2010). Conformational spread as a mechanism for cooperativity in the bacterial flagellar switch. *Science* 327:685–689. DOI: `10.1126/science.1182105`.
- Berg, H. C. (2003). The rotary motor of bacterial flagella. *Annu. Rev. Biochem.* 72:19–54. DOI: `10.1146/annurev.biochem.72.121801.161737`.
- Berry, R. M. & Berg, H. C. (1997). Absence of a barrier to backwards rotation of the bacterial flagellar motor demonstrated with optical tweezers. *Proc. Natl. Acad. Sci. USA* 94:14433–14437. DOI: `10.1073/pnas.94.26.14433`.
- Berry, R. M. & Berg, H. C. (1999). Torque generated by the flagellar motor of *Escherichia coli* while driven backward. *Biophys. J.* 76:580–587. DOI: `10.1016/s0006-3495(99)77226-7`.
- Camalet, S., Jülicher, F. & Prost, J. (1999). Self-organized beating and swimming of internally driven filaments. *Phys. Rev. Lett.* 82:1590–1593. DOI: `10.1103/physrevlett.82.1590`.
- Chen, X. & Berg, H. C. (2000). Torque-speed relationship of the flagellar rotary motor of *Escherichia coli*. *Biophys. J.* 78:1036–1041. DOI: `10.1016/s0006-3495(00)76662-8`.
- Cluzel, P., Surette, M. & Leibler, S. (2000). An ultrasensitive bacterial motor revealed by monitoring signaling proteins in single cells. *Science* 287:1652–1655. DOI: `10.1126/science.287.5458.1652`.
- Duke, T. A. J., Le Novère, N. & Bray, D. (2001). Conformational spread in a ring of proteins: a stochastic approach to allostery. *J. Mol. Biol.* 308:541–553. DOI: `10.1006/jmbi.2001.4610`.
- Erhardt, M., Singer, H. M., Wee, D. H., Keener, J. P. & Hughes, K. T. (2011). An infrequent molecular ruler controls flagellar hook length in *Salmonella enterica*. *EMBO J.* 30:2948–2961. DOI: `10.1038/emboj.2011.185`.
- Gabel, C. V. & Berg, H. C. (2003). The speed of the flagellar rotary motor of *Escherichia coli* varies linearly with protonmotive force. *Proc. Natl. Acad. Sci. USA* 100:8748–8751. DOI: `10.1073/pnas.1533395100`.
- Kinosita, Y., Uchida, N., Nakane, D. & Nishizaka, T. (2016). Direct observation of rotation and steps of the archaellum in the swimming halophilic archaeon *Halobacterium salinarum*. *Nat. Microbiol.* 1:16148. DOI: `10.1038/nmicrobiol.2016.148`.
- Lele, P. P., Hosu, B. G. & Berg, H. C. (2013). Dynamics of mechanosensing in the bacterial flagellar motor. *Proc. Natl. Acad. Sci. USA* 110:11839–11844. DOI: `10.1073/pnas.1305885110`.
- Lo, C.-J., Leake, M. C., Pilizota, T. & Berry, R. M. (2007). Nonequivalence of membrane voltage and ion-gradient as driving forces for the bacterial flagellar motor at low load. *Biophys. J.* 93:294–302. DOI: `10.1529/biophysj.106.095265`.
- Meister, M., Lowe, G. & Berg, H. C. (1987). The proton flux through the bacterial flagellar motor. *Cell* 49:643–650. DOI: `10.1016/0092-8674(87)90540-x`.
- Moriya, N., Minamino, T., Hughes, K. T., Macnab, R. M. & Namba, K. (2006). The type III flagellar export specificity switch is dependent on FliK ruler and a molecular clock. *J. Mol. Biol.* 359:466–478. DOI: `10.1016/j.jmb.2006.03.025`.
- Nord, A. L., Gachon, E., Perez-Carrasco, R., Nirody, J. A., Barducci, A., Berry, R. M. & Pedaci, F. (2017). Catch bond drives stator mechanosensitivity in the bacterial flagellar motor. *Proc. Natl. Acad. Sci. USA* 114:12952–12957. DOI: `10.1073/pnas.1716002114`.
- Pallen, M. J. & Matzke, N. J. (2006). From *The Origin of Species* to the origin of bacterial flagella. *Nat. Rev. Microbiol.* 4:784–790. DOI: `10.1038/nrmicro1493`.
- Reid, S. W., Leake, M. C., Chandler, J. H., Lo, C.-J., Armitage, J. P. & Berry, R. M. (2006). The maximum number of torque-generating units in the flagellar motor of *Escherichia coli* is at least 11. *Proc. Natl. Acad. Sci. USA* 103:8066–8071. DOI: `10.1073/pnas.0509932103`.
- Schnakenberg, J. (1976). Network theory of microscopic and macroscopic behavior of master equation systems. *Rev. Mod. Phys.* 48:571–585. DOI: `10.1103/revmodphys.48.571`.
- Sowa, Y., Rowe, A. D., Leake, M. C., Yakushi, T., Homma, M., Ishijima, A. & Berry, R. M. (2005). Direct observation of steps in rotation of the bacterial flagellar motor. *Nature* 437:916–919. DOI: `10.1038/nature04003`.
- Tipping, M. J., Delalez, N. J., Lim, R., Berry, R. M. & Armitage, J. P. (2013). Load-dependent assembly of the bacterial flagellar motor. *mBio* 4:e00551-13. DOI: `10.1128/mbio.00551-13`.
