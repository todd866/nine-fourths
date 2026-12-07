# Games — Game Theory, Evolutionary Stability, and Strategic Models

This guide indexes the `Games` Lean 4 library ([`lean/mathlib/Games/`](../lean/mathlib/Games/)), its shared Lyapunov stability bridge to `Unification`, the companion exact-rational Rust implementation in [`rust/games/`](../rust/games/README.md), and the boundary between proved conditional theorems and empirical conjecture.

All modules compile under Lean 4 `v4.36.0` with Mathlib, zero `sorry`, zero `native_decide`, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Core Library (`Games/Core.lean`, `Games/Replicator.lean`, `Games/RockPaperScissors.lean`)

### [`Games/Core.lean`](../lean/mathlib/Games/Core.lean) — Normal-Form Games and Equilibrium Existence

- **Mixed strategies on the finite simplex:** `MixedStrategy A := Unification.Landauer.ProbDist A`, together with `simplexSet A`, `convex_simplexSet`, `isClosed_simplexSet`, and `isCompact_simplexSet`.
- **Games among individuals:** `NormalFormGame ι A`, `BimatrixGame A B`, `ZeroSumGame A B`, `SymmetricGame A`. Players throughout are individuals, never institutions or groups treated as unitary agents.
- **Best response and support characterization (proved):**
  - `BimatrixGame.isRowBestResponse_iff_forall_pure`, `BimatrixGame.isRowBestResponse_iff_support_max`, `SymmetricGame.isSymmetricNash_iff_support`: a mixed strategy is a best response iff every pure action in its support attains the maximum payoff against the opponent's mixture.
- **Equilibrium existence (proved):**
  - `bimatrix_2x2_exists_nash`: constructive existence of a mixed-strategy Nash equilibrium in every $2 \times 2$ bimatrix game. *Reduction note:* a $2 \times 2$ game is a low-dimensional reduction forced when a two-party interaction reduces to two binary choices per individual.
  - `ZeroSumGame.minimax` and `ZeroSumGame.exists_nash`: von Neumann's minimax theorem (1928) for every finite nonempty $m \times n$ two-player zero-sum game, proved directly from Mathlib's `geometric_hahn_banach_compact_closed` and `isCompact_simplexSet`.
- **General $n$-player existence (named hypothesis):**
  - `GeneralNashExistenceHypothesis` (Nash 1950, 1951): stated explicitly as a `Prop` rather than a global postulate because Mathlib `v4.36.0` does not yet include Brouwer's or Kakutani's fixed-point theorem.

### [`Games/Replicator.lean`](../lean/mathlib/Games/Replicator.lean) — Evolutionary Stability, Potential Games, and the Stability Bridge

- **Continuous-time replicator dynamics (proved):**
  - `replicatorRHS`, `replicatorRHS_sum_zero` ($\sum_i \dot{x}_i = 0$), `ReplicatorTrajectory`.
  - `klDiv_hasDerivAt_replicator`: reusing `Unification.FeedbackBound.klDiv`, proves along every interior replicator trajectory $x(t)$ that
    $$\frac{d}{dt} D_{\mathrm{KL}}(x^* \parallel x(t)) = -\bigl((x^*)^\top A x(t) - x(t)^\top A x(t)\bigr).$$
- **Evolutionarily Stable Strategies (Maynard Smith & Price 1973; Taylor & Jonker 1978; Hofbauer, Schuster & Sigmund 1979) (proved):**
  - `IsESS`, `ess_invasion_barrier`: every interior or boundary ESS strictly outperforms any distinct mutant below an explicit invasion barrier $\varepsilon_0 > 0$.
  - `interior_ess_strict_global`: every interior ESS satisfies $x^\top A x < (x^*)^\top A x$ globally for all $x \neq x^*$.
  - `interior_ess_klDiv_deriv_neg`, `interior_ess_klDiv_antitone`: $D_{\mathrm{KL}}(x^* \parallel x(t))$ has strictly negative time derivative at every interior point $x(t) \neq x^*$ and is antitone along the flow.
- **Discrete-time replicator dynamics (Kingman 1961; Baum & Eagon 1967) (proved):**
  - `discreteReplicatorStep`: $x'_i = x_i (Ax)_i / (x^\top A x)$ for strictly positive payoffs.
  - `discrete_replicator_symmetric_fitness_increase` and `discrete_replicator_strict_increase_of_ne`: for any doubly symmetric positive payoff matrix $A = A^\top$,
    $$(x^\top A x)\,\exp\bigl(2\,D_{\mathrm{KL}}(x' \parallel x)\bigr) \le (x')^\top A x',$$
    so mean fitness strictly increases at every non-fixed strategy $x' \neq x$.
- **Potential games (Monderer & Shapley 1996) (proved):**
  - `ExactPotentialGame`, `ExactPotentialGame.exists_pure_nash`: every finite nonempty exact potential game has a pure Nash equilibrium at the global maximizer of $\Phi$.
  - `ExactPotentialGame.exists_improvingStep`: deterministic strict better-response dynamics.
  - `symmetric_potential_hasDerivAt_replicator` and `symmetric_potential_monotone_replicator`: for $A = A^\top$, the mean potential $\Phi(x) = \frac{1}{2} x^\top A x$ has replicator derivative equal to the payoff variance $\sum_i x_i ((Ax)_i - x^\top A x)^2 \ge 0$.

### [`Games/RockPaperScissors.lean`](../lean/mathlib/Games/RockPaperScissors.lean) — Cyclic Dominance and Three Dynamical Regimes

- *Reduction note:* $3 \times 3$ cyclic Rock–Paper–Scissors is a low-dimensional reduction forced when three distinct morphs or microbial strains exhibit cyclic non-transitive pairwise dominance (`Paper > Rock > Scissors > Paper`) with symmetric encounter rates and uniform tie offset $t$ (or win/loss payoffs $a, -b$).
- **Master KL identity (proved):**
  - `cyclicRPS_center_isSymmetricNash`: $x^* = (1/3, 1/3, 1/3)$ is an interior symmetric Nash equilibrium for all $(t, a, b)$.
  - `cyclicRPS_klDiv_hasDerivAt` and `tieRPS_klDiv_hasDerivAt`:
    $$\frac{d}{d\tau} D_{\mathrm{KL}}(x^* \parallel x(\tau)) = \left(t - \frac{a - b}{2}\right) \sum_{i=1}^{3}\left(x_i(\tau) - \frac{1}{3}\right)^2.$$
    For tie-payoff RPS ($a = b = 1$, tie $\varepsilon$), this is $\varepsilon \cdot \mathrm{rpsDistSq}(x(\tau))$.
- **Exhaustive three-regime classification (proved):**
  1. **Zero-sum ($\varepsilon = 0$, or $2t = a - b$):** `zeroSumRPS_klDiv_conserved` and `zeroSumRPS_product_conserved` — both $D_{\mathrm{KL}}(x^* \parallel x(\tau))$ and $x_0 x_1 x_2$ are exact constants of motion (closed orbits).
  2. **Negative tie payoff ($\varepsilon < 0$, or $2t < a - b$, self-crowding penalty):** `cyclicRPS_convergent_isESS`, `tieRPS_neg_isESS`, `tieRPS_neg_continuousLyapunov` — $x^*$ is a global interior ESS and $D_{\mathrm{KL}}$ descends monotonically via `ContinuousLyapunovDescent`.
  3. **Positive tie payoff ($\varepsilon > 0$, or $2t > a - b$, self-play advantage):** `cyclicRPS_divergent_not_isESS`, `cyclicRPS_divergent_klDiv_increases`, `tieRPS_pos_klDiv_increases` — $x^*$ fails ESS and $D_{\mathrm{KL}}$ increases strictly off $x^*$ (cycling out toward the heteroclinic boundary).

---

## 2. The Shared Lyapunov Stability Bridge to `Unification`

Pricing configurations alone does not select among them without dynamics that descend to a stable set. `Games/Replicator.lean` isolates two shared abstract Lyapunov structures and proves that both the physical modules in `Unification` and the game-theoretic modules in `Games` instantiate them:

| Shared structure | Abstract theorems proved once | Physics / `Unification` instantiation | Games instantiation |
|---|---|---|---|
| `FiniteLyapunovDescent V S step` | `antitone_orbit`, `fixed_mem_stable`, `reaches_stable_at_bound` ($\le \|\mathrm{image}\,V\| - 1$ steps), `stays_in_stable_from_bound`, `periodicPts_subset_stable` | `dissipationShedding_to_finiteLyapunovDescent`: `Unification.DissipationLyapunov.DissipationShedding` ($V = \text{dissipation}$, $S = \{f \mid \mathrm{Injective}\,f\}$, selecting $\lambda = 1$) | `potentialImproving_to_finiteLyapunovDescent`: `ExactPotentialGame.PotentialImprovingStep` ($V = -\Phi$, $S = \{a \mid \mathrm{IsPureNash}\,a\}$) |
| `ContinuousLyapunovDescent V V'` | `antitone`, `zero_after` | `coupledPair_to_continuousLyapunovDescent`: `Unification.Synchrony.CoupledPair` ($V(t) = \|\mathrm{err}(t)\|^2$, $V'(t) = -4\kappa\|\mathrm{err}(t)\|^2$) | `interior_ess_to_continuousLyapunovDescent` ($V(t) = D_{\mathrm{KL}}(x^* \parallel x(t))$ via `Unification.FeedbackBound.klDiv`); `tieRPS_neg_continuousLyapunov` |
| Kuramoto–Price bridge | `kuramoto_cooperation_at_potential_minimum` | `Unification.OrderParameter.order_eq_one_iff` + `Unification.AlignmentArrow.kuramotoPotential_min_iff_aligned` | `Games.Papers.FractalCooperation`: cooperative trait $r(\theta)$ attains $1$ iff phase-aligned at the global minimum of `kuramotoPotential K` |

What this bridge proves: discrete dissipation shedding on cuts and discrete best-response ascent in potential games share the same combinatorial descent theorem, and continuous ESS replicator descent and diffusive pair synchronization share the same continuous Lyapunov descent structure. Any claim that physical record selection is literally an evolutionary game remains **CONJECTURE**.

---

## 3. Strategic Models (`Games/Papers/`)

Every model module enforces four methodological rules:
1. **Incentive structure and equilibrium claim:** proved as Lean theorems.
2. **Operational diagnostic signature:** derived as an explicit predicate (`def ...Signature`) with a theorem showing that equilibrium or regime membership implies it.
3. **Empirical verdict:** kept in documentation only, never stated as a theorem (epistemically underdetermined by the formal incentive core).
4. **Individual players:** every agent in every formal model is an individual; whenever an empirical illustration mentions a hospital, insurer, firm, or state, the actors in the model are the specific individuals bearing the payoffs.

| Lean module (`Games/Papers/`) | Individual players | Proved formal core | Derived diagnostic predicate | Empirical scope (descriptive only) |
|---|---|---|---|---|
| [`CoordinationProblem.lean`](../lean/mathlib/Games/Papers/CoordinationProblem.lean) | Individual senior & junior practitioners (clinicians, pilots) | `hard_weapons_soft_targets_matching`; `audit_asymmetry_steep_strictly_dominates`; `protocol_ratchet_dilemma` (unique pure NE `(steep, steep)` on irreducible tasks under $\alpha \Delta W < L$); `protected_peer_space_stabilizes_flat` | `ProtocolOssificationSignature` (`pureNash_exhibits_ossification_signature`) | Institutional incident attribution across aviation, medicine, and nuclear operations |
| [`NegativeSumConversion.lean`](../lean/mathlib/Games/Papers/NegativeSumConversion.lean) | Individual bargaining parties $A$ and $B$ | `nash_bargaining_share_maximizes`; `S_mul_credPremium_interior` & `partial_saturation`; `conversion_requires_asymmetry`; `conversion_threshold_iff` (both regimes); `comparative_statics_LB_reversal`; `netBenefit_strictMono_horizon`; `toy_disutility_flattens_slope`; `private_channel_round_gain_pos`; `visible_signal_public_channel_pos` | `ConversionRegimeSignature` (`conversion_rational_iff_signature`) | Hawkes point-process diffusion estimation and historical/ethnographic case attribution |
| [`GameTheoreticFalsifiability.lean`](../lean/mathlib/Games/Papers/GameTheoreticFalsifiability.lean) | Individual strategic agent & individual empirical analyst | `counterfactual_indistinguishability` (off-path strategies identical on realized history); `exists_fiber_card_ge` & `fiber_card_bound_pow_two` ($\|G\| \le \|Y\| \cdot \|\pi^{-1}(y)\|$); `worked_example_20_dims_3_endpoints` ($\ge 349{,}526$); `pushforward_eq_of_same_fiber` (sample-size invariance); `product_projection_refines_endpoint` | `StrategicFingerprint` (`strategicFingerprint_discriminates`) | Measure-theoretic partial identification and clinical refusal-signalling cases |
| [`FractalCooperation.lean`](../lean/mathlib/Games/Papers/FractalCooperation.lean) | Individual coupled biological units / nodes $i : \mathrm{Fin}\,N$ | `price_equation_exact` (Price 1970); `cooperation_persists_iff`; `participationRatio_bounds` ($1 \le D_{\mathrm{eff}} \le m$, equality iff flat spectrum); `kuramoto_cooperation_at_potential_minimum` (bridge to `OrderParameter` & `AlignmentArrow`); `transmission_control_flips_cooperation_persistence` | `TopologyControlledTransmissionSignature` | Random geometric graph simulations and mycorrhizal network experiments (Kiers et al. 2011) |
| [`PaddingHoldupInsurance.lean`](../lean/mathlib/Games/Papers/PaddingHoldupInsurance.lean) | Individual billing director & individual claims-review manager (explicitly no corporate agent) | `phi_le_half_r` (max at balanced leverage $a = 1$); `tullock_contest_nash` (global interior NE for all $a > 0, 0 < r \le 1$); `resting_state_exists_and_floor` (IVT + transparency floor $\varphi(W_0 + \rho)$); `rangeW_hasDerivAt_and_bound` ($W' \le (1 - W_0)/(3\sqrt{3}\kappa)$); `resting_state_unique` | `InsulationDiagnosticSignature` (`resting_state_exhibits_insulation_signature`) | Health-care administrative cost attribution; S-curve fold bifurcation numerical branches |
| [`DimensionalCollapseStrategic.lean`](../lean/mathlib/Games/Papers/DimensionalCollapseStrategic.lean) | Individual strategic decision-makers acting across $D$ domains | `horizon_relative_sign_flip`; `operational_collapse_iff`; `nextGen_loaded_ge_zeroLoad` & `supercritical_zeroLoad_implies_loaded` (Collatz–Wielandt lower bound); `subcritical_zeroLoad_can_become_supercritical`; `lower_release_raises_equilibrium` | `CrossDomainCascadeSignature` (`positive_load_triggers_cascade_signature`) | Exploratory great-power panel analysis (1900–1914, 1925–1939, 2012–2014) |
| [`ResourceTwins.lean`](../lean/mathlib/Games/Papers/ResourceTwins.lean) | Individual households (single-earner vs $k$ sharers), individual letting agent, individual vote-seeking legislator | `pooled_bid_identity` ($1/k < 1$, higher max bid, strictly lower rent-to-income ratio); `screening_hides_exclusion_from_price_index` ($\Delta r = 0$ with incumbent access $= 0$); `unfranchised_policy_dominates_for_legislator`; `electoral_threat_flips_incumbent_vote` | `RationedAccessSignature` (`screening_exhibits_rationed_access_signature`) | Body-of-distribution pooled-bid premium and access-denominated rental indices |
| [`ReplacementPoolOrganizes.lean`](../lean/mathlib/Games/Papers/ReplacementPoolOrganizes.lean) | Individual incumbent leader, individual winning-coalition members ($W$), individual aspirants ($S \setminus W$) | `loyalty_norm_under_substitutability` ($\kappa = 0$); `deeper_pool_lowers_retention_rent`; `coordination_breaks_loyalty_norm` (exact critical $\kappa^*$); `destabilization_corner_regimes` ($D = \kappa A$ corner logic); `low_WS_high_kA_simultaneously_feasible` | `CounterEliteCoordinationSignature` (`counter_elite_phase_exhibits_signature`) | Historical case scoring across Tokugawa-to-Bakumatsu, late Qing, and late Soviet transitions |

---

## 4. Empirical Contact Levels

- **L0 (abstract):** pure structural or algebraic theorem naming no empirical system.
- **L1 (instantiated):** hypotheses mapped to a named empirical system with published provenance; Lean proves what the theorem implies from those hypotheses.
- **L2 (anchored):** published measurements with uncertainties enter Lean as explicit rational intervals (hypotheses, never theorems).
- **L3 (open prediction):** a discriminating quantitative consequence fixed by the model that has not yet been measured with uncertainties.

| Module | Level | Empirical system | Provenance & hypothesis structure | What it shows / next step |
|---|---|---|---|---|
| `Games/RockPaperScissors.lean` (`SideBlotchedLizardContact`) | **L1** | Side-blotched lizards (*Uta stansburiana*): orange, blue, and yellow male morphs | B. Sinervo & C. M. Lively, *Nature* **380** (1996), 240–243, DOI `10.1038/380240a0`. Entered as `SideBlotchedLizardContact`. | `lizard_contact_regime_classification`: `rpsCenter` is the interior Nash equilibrium, with regime fixed by $\operatorname{sign}(2t - (a - b))$. To reach L2: enter published fitness-matrix intervals with field standard errors. |
| `Games/RockPaperScissors.lean` (`ColicinEColiContact`) | **L1** | Colicinogenic *Escherichia coli*: producing ($C$), sensitive ($S$), and resistant ($R$) strains | B. Kerr, M. A. Riley, M. W. Feldman & B. J. M. Bohannan, *Nature* **418** (2002), 171–174, DOI `10.1038/nature00823`. Entered as `ColicinEColiContact`. | `colicin_wellMixed_cycles_out`: when $a - b < 2t$, homogeneous replicator dynamics fail ESS and drive $D_{\mathrm{KL}}$ upward toward boundary extinction. To reach L2: certify $a - b < 2t$ across measured growth/killing rate intervals. |
| `Games/Core.lean`, `Games/Replicator.lean` | **L0 / L1** | Abstract normal-form, zero-sum, evolutionary, and potential games | von Neumann 1928; Nash 1950, 1951; Maynard Smith & Price 1973; Monderer & Shapley 1996 | Inherits L1 ecological contact through `Games/RockPaperScissors.lean`. |
| `Games/Papers/PaddingHoldupInsurance.lean` | **L1 / L3** | Billing and prior-authorization administrative contests | Tullock (1980); Jensen & Meckling (1976) | **L3 open test:** comparing capitated/global-budget systems against per-item administered fee schedules on full administrative cost per dollar collected including prior authorization. |
| `Games/Papers/ResourceTwins.lean` | **L1 / L3** | Urban rental application queues | Pooled-bid screening mechanism | **L3 open measurements:** (1) room-vs-dwelling pooled-bid premium across suburbs; (2) access-denominated rental affordability index by income decile. |
| `Games/Papers/FractalCooperation.lean` | **L1** | Mycorrhizal fungal networks and coupled oscillator graphs | Kiers et al. (2011), *Science* **333**, 880–882, DOI `10.1126/science.1208473`; Price (1970) | To reach L2: network-topology manipulations measuring both Laplacian $D_{\mathrm{eff}}$ and partner-allocation recovery time with uncertainties. |
| Remaining `Games/Papers/*` modules | **L0 / L1** | Social, clinical, institutional, and macrohistorical strategic games | See references below | Incentive cores proved; empirical attribution remains underdetermined. |

---

## 5. What Stays CONJECTURE

1. **Physical selection as evolutionary stability:** although `FiniteLyapunovDescent` and `ContinuousLyapunovDescent` prove an exact structural match between `Unification.DissipationLyapunov` / `Unification.Synchrony` and potential-game / ESS replicator dynamics, identifying physical whole-to-record selection with an evolutionary game remains **CONJECTURE**.
2. **General $n$-player mixed Nash existence (`GeneralNashExistenceHypothesis`):** proved unconditionally for all $2 \times 2$ bimatrix games and all finite $m \times n$ two-player zero-sum games; general $n$-player existence awaits Brouwer/Kakutani fixed-point formalization in Mathlib.
3. **S-curve bistability in `PaddingHoldupInsurance.lean`:** existence with the transparency floor $\varphi(W_0 + \rho)$ and uniqueness under $\varphi(1 - W_0) < 3\sqrt{3}\kappa$ are proved; the three-crossing fold-bifurcation parameter region is not yet formalized in Lean.
4. **Empirical verdicts across all strategic models:** by `GameTheoreticFalsifiability.lean` (`counterfactual_indistinguishability`, `exists_fiber_card_ge`), proving an incentive structure and deriving its diagnostic signature never proves that a specific historical or clinical case was produced by that mechanism alone.

---

## 6. Companion Rust Implementation

[`rust/games/`](../rust/games/README.md) provides a zero-dependency exact-rational and verified floating-point implementation of `Games.Core`, `Games.Replicator`, `Games.RockPaperScissors`, and `Unification.Engine.GameChoice`, checked bit-for-bit against golden vectors exported directly from Lean 4 (`rust/games/tests/golden/lean_games_ref.json`) and cross-checked against independent Python/`fractions`/NumPy routines ([`rust/games/CROSS_CHECK_REPORT.md`](../rust/games/CROSS_CHECK_REPORT.md)).

---

## 7. References

| Reference | Venue | Vol, Pages (Year) | DOI |
|---|---|---|---|
| J. von Neumann, *Zur Theorie der Gesellschaftsspiele* | *Math. Ann.* | **100**, 295–320 (1928) | `10.1007/BF01448847` |
| J. F. Nash, *Equilibrium points in n-person games* | *Proc. Natl. Acad. Sci. USA* | **36**, 48–49 (1950) | `10.1073/pnas.36.1.48` |
| J. F. Nash, *The bargaining problem* | *Econometrica* | **18**, 155–162 (1950) | `10.2307/1907266` |
| J. F. Nash, *Non-cooperative games* | *Ann. of Math.* | **54**, 286–295 (1951) | `10.2307/1969529` |
| J. F. C. Kingman, *A mathematical problem in population genetics* | *Math. Proc. Cambridge Philos. Soc.* | **57**, 574–582 (1961) | `10.1017/S0305004100035635` |
| L. E. Baum & J. A. Eagon, *An inequality with applications to statistical estimation...* | *Bull. Amer. Math. Soc.* | **73**, 360–363 (1967) | `10.1090/S0002-9904-1967-11751-8` |
| G. R. Price, *Selection and covariance* | *Nature* | **227**, 520–521 (1970) | `10.1038/227520a0` |
| A. G. Hawkes, *Spectra of some self-exciting and mutually exciting point processes* | *Biometrika* | **58**, 83–90 (1971) | `10.1093/biomet/58.1.83` |
| J. Maynard Smith & G. R. Price, *The logic of animal conflict* | *Nature* | **246**, 15–18 (1973) | `10.1038/246015a0` |
| M. Spence, *Job market signaling* | *Q. J. Econ.* | **87**, 355–374 (1973) | `10.2307/1882010` |
| A. Zahavi, *Mate selection—a selection for a handicap* | *J. Theor. Biol.* | **53**, 205–214 (1975) | `10.1016/0022-5193(75)90111-3` |
| M. C. Jensen & W. H. Meckling, *Theory of the firm* | *J. Financ. Econ.* | **3**, 305–360 (1976) | `10.1016/0304-405X(76)90026-X` |
| M. Granovetter, *Threshold models of collective behavior* | *Am. J. Sociol.* | **83**, 1420–1443 (1978) | `10.1086/226707` |
| P. D. Taylor & L. B. Jonker, *Evolutionary stable strategies and game dynamics* | *Math. Biosci.* | **40**, 145–156 (1978) | `10.1016/0025-5564(78)90077-9` |
| J. Hofbauer, P. Schuster & K. Sigmund, *A note on evolutionary stable strategies and game dynamics* | *J. Theor. Biol.* | **81**, 609–612 (1979) | `10.1016/0022-5193(79)90058-4` |
| A. Grafen, *Biological signals as handicaps* | *J. Theor. Biol.* | **144**, 517–546 (1990) | `10.1016/S0022-5193(05)80088-8` |
| O. Diekmann, J. A. P. Heesterbeek & J. A. J. Metz, *Basic reproduction ratio $R_0$...* | *J. Math. Biol.* | **28**, 365–382 (1990) | `10.1007/BF00178324` |
| J. Hirshleifer, *The paradox of power* | *Economics & Politics* | **3**, 177–200 (1991) | `10.1111/j.1468-0343.1991.tb00046.x` |
| T. Kuran, *Now out of never* | *World Politics* | **44**, 7–48 (1991) | `10.2307/2010422` |
| J. D. Fearon, *Rationalist explanations for war* | *Int. Organ.* | **49**, 379–414 (1995) | `10.1017/S0020818300033324` |
| B. Sinervo & C. M. Lively, *The rock–paper–scissors game and the evolution of alternative male strategies* | *Nature* | **380**, 240–243 (1996) | `10.1038/380240a0` |
| D. Monderer & L. S. Shapley, *Potential games* | *Games Econ. Behav.* | **14**, 124–143 (1996) | `10.1006/game.1996.0044` |
| L. A. Stole & J. Zwiebel, *Intra-firm bargaining under non-binding contracts* | *Rev. Econ. Stud.* | **63**, 375–410 (1996) | `10.2307/2297888` |
| L. M. Pecora & T. L. Carroll, *Master stability functions for synchronized coupled systems* | *Phys. Rev. Lett.* | **80**, 2109–2112 (1998) | `10.1103/PhysRevLett.80.2109` |
| B. Kerr, M. A. Riley, M. W. Feldman & B. J. M. Bohannan, *Local dispersal promotes biodiversity in a real-life game of rock–paper–scissors* | *Nature* | **418**, 171–174 (2002) | `10.1038/nature00823` |
| P. van den Driessche & J. Watmough, *Reproduction numbers and sub-threshold endemic equilibria* | *Math. Biosci.* | **180**, 29–48 (2002) | `10.1016/S0025-5564(02)00108-6` |
| M. Scheffer et al., *Early-warning signals for critical transitions* | *Nature* | **461**, 53–59 (2009) | `10.1038/nature08227` |
| S. V. Buldyrev et al., *Catastrophic cascade of failures in interdependent networks* | *Nature* | **464**, 1025–1028 (2010) | `10.1038/nature08932` |
| E. T. Kiers et al., *Reciprocal rewards stabilize cooperation in the mycorrhizal symbiosis* | *Science* | **333**, 880–882 (2011) | `10.1126/science.1208473` |
| A. S. Marcum & J. N. Brown, *Overthrowing the "loyalty norm"* | *J. Confl. Resolut.* | **60**, 256–282 (2016) | `10.1177/0022002714540469` |
