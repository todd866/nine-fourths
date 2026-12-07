# Camera vs. Engine Economics, Public Prediction, and Choice of Game

Formal Lean 4 modules under [`lean/mathlib/Unification/Engine/`](../lean/mathlib/Unification/Engine/) (`PublicPrediction`, `Performativity`, `GameChoice`), boundary ledger (theorem, counterexample, observable signature), and empirical contact levels (`L0`–`L3`).

---

## 1. Thesis

Author's statement of the thesis: economics supplies rules for games that individuals can play, not necessarily the only game individuals can play.

Restated in formal terms:

1. **Models are rules for playable games, not uniquely forced laws.** A published economic theory can supply a public signal and a coherent rule set that individuals coordinate around (MacKenzie 2006, *An Engine, Not a Camera*). When a game has multiple strict equilibria, publishing a theory can select one of them and make itself true—without proving that its equilibrium, or its game, is the only game individuals can play.
2. **Individuals are the players.** Every formal player in `Unification/Engine/` is an individual (`i : ι`), never a firm, state, or group treated as a unitary agent. A "leader" is a named role (`leader : ι`) held by a single individual whose take is constrained by what other individuals can obtain by exiting.
3. **The rule set itself can be chosen—and a single-regime record underdetermines the menu.** Drawing on Wengrow and Graeber (2015) and Graeber and Wengrow (2021) for the structural hypothesis that rule sets can alternate across seasons (while marking their historical frequency claims strictly **underdetermined** rather than proved), individuals with seasonally varying payoffs can do strictly better by switching between hierarchical and egalitarian rule sets than by locking into either one. Observing one season's play—or observing a theory predict accurately on a single equilibrium path—does not identify what other games were available.
4. **Economics is sometimes a camera.** The engine view is not universal. Where every individual has a strictly dominant action, where a game has a unique Nash equilibrium, or where aggregate reaction to a published forecast has zero sensitivity, publication cannot move the realized outcome: the model is strictly a camera.

---

## 2. Lean Module Index (`Unification/Engine/`)

All three modules compile under Lean `v4.36.0` / Mathlib with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

| Module | Core subject | Main proved theorems |
| --- | --- | --- |
| [`PublicPrediction.lean`](../lean/mathlib/Unification/Engine/PublicPrediction.lean) | Public prediction under individual reaction (Grunberg & Modigliani 1954; Simon 1954) | `exists_correct_public_prediction` (1-D Brouwer via IVT); `correct_public_ne_private`; `camera_unique_prediction`; `underdog_unique_prediction`; `underdog_bracket_down`, `underdog_bracket_up`; `contraction_unique_prediction`; `bandwagon_multiple_predictions` (3 self-fulfilling predictions on $[0, 1]$); `thresholdFlip_no_self_fulfilling` (discontinuous counterexample). |
| [`Performativity.lean`](../lean/mathlib/Unification/Engine/Performativity.lean) | Camera vs. engine, Aumann correlated equilibrium selection, identification failure, and camera counter-cases (MacKenzie 2006; Aumann 1974, 1987) | `isEngine_iff_not_isCamera`; `camera_not_both_selfFulfilling`; `engine_of_two_selfFulfilling`; `nash_support_isPublicCorrelatedEq`; `strict_nash_public_signal`; `multiple_strict_eq_engine`; `conventionGame_is_engine`; `predictive_success_does_not_identify_unique_eq`; `observed_play_underdetermines_game`; `camera_of_unique_nash`; `strict_dominance_unique_correlated_eq`; `camera_of_strict_dominance`; `dominanceGame_unique_eq`. |
| [`GameChoice.lean`](../lean/mathlib/Unification/Engine/GameChoice.lean) | Choice of game, exit-bounded extraction, enclosure, seasonal switching, and single-season underdetermination (Vehrencamp 1983; Carneiro 1970; Wengrow & Graeber 2015) | `stay_equilibrium_iff_ir`; `exit_caps_leader_take`; `exit_caps_leader_take_uniform`; `exit_cap_is_sharp`; `enclosure_raises_extraction_exact`; `enclosure_strictly_raises_extraction`; `complete_enclosure_captures_full_surplus`; `switching_dominates_fixed_rule`; `switching_dominates_with_cost_iff`; `seasonalHunt_switching_dominates`; `seasonalHunt_high_cost_blocks_switch`; `single_season_record_underdetermines_menu`; `two_season_switch_identifies_multiplicity`; `constant_play_does_not_exclude_unused_game`. |

---

## 3. Claim Boundary Ledger (Theorem, Counterexample, Observable Signature)

### Claim 1: "Publishing a prediction makes accurate prediction impossible because individuals react to it"

- **When its negation is a theorem (Grunberg & Modigliani 1954; Simon 1954):** whenever individuals' combined reaction `react : ℝ → ℝ` is continuous and maps a closed bounded interval $[a, b]$ into itself, a self-fulfilling public prediction $p^* \in [a, b]$ with $\mathrm{react}(p^*) = p^*$ always exists (`ReactionModel.exists_correct_public_prediction`). Under an **underdog effect** (`AntitoneOn`) or a **contraction** ($K < 1$), $p^*$ is unique (`underdog_unique_prediction`, `contraction_unique_prediction`).
- **Counterexample where existence fails:** continuity is essential. The discontinuous threshold-flip reaction `thresholdFlip p = if p < 1/2 then 1 else 0` maps $[0, 1]$ into $[0, 1]$ yet has no self-fulfilling prediction (`thresholdFlip_no_self_fulfilling`).
- **Counterexample where uniqueness fails:** under a strong **bandwagon effect** (`MonotoneOn`), `bandwagonCubic p = 3 p^2 - 2 p^3` is smooth and monotone on $[0, 1]$ with three distinct self-fulfilling predictions ($0, 1/2, 1$; `bandwagon_multiple_predictions`).
- **Observable signature:** compare outcomes under private (unannounced) vs. public forecasts. Whenever $\mathrm{react}(p_{\mathrm{priv}}) \neq p_{\mathrm{priv}}$, every accurate public forecast shifts away from the unannounced baseline (`correct_public_ne_private`). Underdog reactions produce a dampening bracket (`underdog_bracket_down`, `underdog_bracket_up`); strong bandwagon reactions produce path-dependent multiplicity across published forecasts.

### Claim 2: "Economics is an engine, not a camera" (MacKenzie 2006)

- **When "engine" is a theorem:** in any normal-form game of individuals with two distinct strict Nash equilibria $s_1 \neq s_2$, publishing a theory acts as a public signal inducing an Aumann correlated equilibrium (`strict_nash_public_signal`), making two mutually incompatible theories each strictly self-fulfilling (`multiple_strict_eq_engine`, instantiated on `conventionGame_is_engine`). Since a camera can never make two incompatible theories both self-fulfilling (`camera_not_both_selfFulfilling`), the publication system is strictly an engine (`engine_of_two_selfFulfilling`).
- **Counter-case — precisely when economics IS a camera:**
  1. *Zero reaction sensitivity:* `ReactionModel.IsCamera` forces $p^* = p_{\mathrm{priv}}$ uniquely (`camera_unique_prediction`).
  2. *Unique Nash equilibrium:* if $G$ has a unique Nash equilibrium and every published theory settles at a Nash equilibrium, realized play is invariant (`camera_of_unique_nash`).
  3. *Strict dominance:* if every individual $i$ has a strictly dominant action $d_i$, then every Aumann correlated equilibrium puts all positive probability exclusively on $d$ (`strict_dominance_unique_correlated_eq`, instantiated in `dominanceGame_unique_eq`). No belief-mediated public signal can alter realized play (`camera_of_strict_dominance`).
- **Observable signature:** a single stationary equilibrium cannot separate camera from engine. An engine leaves **post-adoption convergence** toward a newly published model's prescriptions followed by shifts when the convention breaks (MacKenzie & Millo 2003; Rubinstein 1994); a camera leaves invariance across changes in the published model.

### Claim 3: "If a theory predicts behavior accurately, its game is the game individuals are playing"

- **Why this fails (identification-failure theorem):** `predictive_success_does_not_identify_unique_eq` and `observed_play_underdetermines_game` exhibit two distinct games (`dominanceGame` vs. `conventionGame`) agreeing on realized profile (`allFalse`), realized payoffs (`2`), strict Nash stability, and 100% predictive accuracy—yet `dominanceGame` is a unique-equilibrium camera while `conventionGame` is a two-equilibrium engine. This aligns structurally with `Games.Papers.GameTheoreticFalsifiability`.
- **When identification succeeds:** only via evidence probing off-equilibrium or cross-regime structure (exogenous variation in the public signal, out-of-equilibrium perturbations, or independent structural constraints).

### Claim 4: "Exit bounds extraction, and enclosure raises what a leader can take"

- **When it is a theorem:** in a participation game of individuals (`stay_equilibrium_iff_ir`), if total distributed payoffs satisfy $\sum_i u_i \le S$ and every non-leader $i \neq \mathrm{leader}$ can unilaterally exit for `outside i`, the leader can take at most $S - \sum_{i \neq \mathrm{leader}} \mathrm{outside}_i$ (`exit_caps_leader_take`, `exit_caps_leader_take_uniform`), and this cap is sharp (`exit_cap_is_sharp`). Lowering non-leaders' outside options raises attainable extraction by **exactly** `lostOutsideValue` (`enclosure_raises_extraction_exact`, `enclosure_strictly_raises_extraction`, `complete_enclosure_captures_full_surplus`).
- **Counterexamples where it fails:** (1) physical coercion blocking unilateral exit; (2) surplus-destroying enclosure where total output $S$ falls by more than `lostOutsideValue`; (3) absence of a clumped, defensible surplus worth monopolizing (Smith & Codding 2021; Perret & Currie 2023).

### Claim 5: "Seasonal switching beats locking into one rule set, and single-season records underdetermine the menu"

- **When switching dominance is a theorem:** when payoffs invert across dispersal and aggregation, seasonal switching strictly Pareto-dominates both fixed rules at zero transition cost (`switching_dominates_fixed_rule`, `seasonalHunt_switching_dominates`). With transition cost $c$, switching dominates iff $c$ lies below both seasonal payoff margins (`switching_dominates_with_cost_iff`).
- **Counterexample where switching fails:** high institutional transition cost breaks switching dominance (`seasonalHunt_high_cost_blocks_switch`).
- **Single-season underdetermination:** `single_season_record_underdetermines_menu` proves a single season's record cannot distinguish a one-rule world from a two-rule switching world; `constant_play_does_not_exclude_unused_game` proves even constant play across all seasons does not exclude latent unused rules. Observing a cross-season switch (`R.policy s₁ ≠ R.policy s₂`) positively certifies `2 ≤ R.menu.card` (`two_season_switch_identifies_multiplicity`).
- **Epistemic status of deep-prehistory generalization:** recorded as `EpistemicStatus.underdetermined` (`graeberWengrowSeasonalHypothesis`, `graeberWengrowInstitutionalChoiceHypothesis`). Ethnographic cases are documented (Mauss 1904–1905 / 2013; Wengrow & Graeber 2015), while broad deep-time frequency claims remain contested (Scheidel 2022; Feinman 2022; Smith 2022; Singh & Glowacki 2022).

---

## 4. Empirical Contact Levels and Open Predictions

| Module / Result | Level | Empirical system & verified citations | Status / next step |
| --- | --- | --- | --- |
| `PublicPrediction` | **L0 / L1** | Pre-election polls and macroeconomic forecasts (Grunberg & Modigliani 1954; Simon 1954; Merton 1948; Lucas 1976) | **L3-1:** measure local reaction slope $\partial(\mathrm{react}\,p)/\partial p$ in disclosure experiments to classify underdog vs. contraction vs. bandwagon multiplicity. |
| `Performativity` (engine) | **L1** (L2 candidate) | CBOE Black–Scholes adoption and post-1987 volatility skew (Black & Scholes 1973; Black 1975; Rubinstein 1985, 1994; MacKenzie & Millo 2003; MacKenzie 2006) | To reach L2: transcribe published pricing-error intervals into rational-interval hypotheses (noting liquidity and transaction-cost confounds). |
| `Performativity` (camera boundary) | **L0 / L1** | Dominance-solvable mechanisms (Aumann 1974, 1987) | Formal boundary of performativity; testable by contrasting dominant-strategy vs. coordination treatments under public signals. |
| `GameChoice` (exit & enclosure) | **L1** (L2 candidate) | Exit-bounded skew and circumscription (Vehrencamp 1983; Carneiro 1970; Smith & Codding 2021; Perret & Currie 2023) | To reach L2: anchor outside-option vs. extraction-share intervals while checking fixed-surplus $S$. |
| `GameChoice` (seasonal switching) | **L0 / L1** (`underdetermined` historically) | Ethnographic seasonal alternation (Mauss 2013; Wengrow & Graeber 2015) vs. critiques (Scheidel 2022; Feinman 2022; Smith 2022; Singh & Glowacki 2022) | **L3-2:** paired multi-season archaeological deposits of the same population testing `two_season_switch_identifies_multiplicity`. |

---

## 5. References

- R. J. Aumann (1974), *J. Math. Econ.* **1**(1), 67–96, DOI `10.1016/0304-4068(74)90037-8`.
- R. J. Aumann (1987), *Econometrica* **55**(1), 1, DOI `10.2307/1911154`.
- F. Black (1975), *Financial Analysts Journal* **31**(4), 36–41, DOI `10.2469/faj.v31.n4.36`.
- F. Black & M. Scholes (1973), *J. Polit. Econ.* **81**(3), 637–654, DOI `10.1086/260062`.
- R. L. Carneiro (1970), *Science* **169**(3947), 733–738, DOI `10.1126/science.169.3947.733`.
- W. N. Espeland & M. Sauder (2007), *Am. J. Sociol.* **113**(1), 1–40, DOI `10.1086/517897`.
- G. Feinman (2022), *Cliodynamics*, DOI `10.21237/c7clio0057267`.
- F. Ferraro, J. Pfeffer & R. I. Sutton (2005), *Acad. Manag. Rev.* **30**(1), 8–24, DOI `10.5465/amr.2005.15281412`.
- C. A. E. Goodhart (1984), in *Monetary Theory and Practice*, Macmillan, 91–121, DOI `10.1007/978-1-349-17295-5_4`.
- D. Graeber & D. Wengrow (2021), *The Dawn of Everything: A New History of Humanity*, Farrar, Straus and Giroux.
- E. Grunberg & F. Modigliani (1954), *J. Polit. Econ.* **62**(6), 465–478, DOI `10.1086/257604`.
- R. E. Lucas (1976), *Carnegie-Rochester Conf. Ser. Public Policy* **1**, 19–46, DOI `10.1016/s0167-2231(76)80003-6`.
- D. MacKenzie (2006), *An Engine, Not a Camera*, MIT Press, DOI `10.7551/mitpress/9780262134606.001.0001`.
- D. MacKenzie & Y. Millo (2003), *Am. J. Sociol.* **109**(1), 107–145, DOI `10.1086/374404`.
- M. Mauss (2013 [orig. 1904–1905]), *Seasonal Variations of the Eskimo*, Routledge, DOI `10.4324/9781315017709`.
- R. K. Merton (1948), *The Antioch Review* **8**(2), 193, DOI `10.2307/4609267`.
- C. Perret & T. E. Currie (2023), *Phil. Trans. R. Soc. B* **378**(1883), DOI `10.1098/rstb.2022.0291`.
- M. Rubinstein (1985), *J. Finance* **40**(2), 455–480, DOI `10.1111/j.1540-6261.1985.tb04967.x`.
- M. Rubinstein (1994), *J. Finance* **49**(3), 771–818, DOI `10.1111/j.1540-6261.1994.tb00079.x`.
- W. Scheidel (2022), *Cliodynamics*, DOI `10.21237/c7clio0057266`.
- H. A. Simon (1954), *Public Opinion Quarterly* **18**(3), 245, DOI `10.1086/266513`.
- M. Singh & L. Glowacki (2022), *Evol. Hum. Behav.* **43**(5), 418–431, DOI `10.1016/j.evolhumbehav.2022.07.003`.
- E. A. Smith & B. F. Codding (2021), *PNAS* **118**(13), DOI `10.1073/pnas.2016134118`.
- M. E. Smith (2022), *Cliodynamics*, DOI `10.21237/c7clio0057262`.
- M. Strathern (1997), *European Review* **5**(3), 305–321, DOI `10.1002/(sici)1234-981x(199707)5:3<305::aid-euro184>3.0.co;2-4`.
- I. Todd (2025), *BioSystems* **258**, 105608, DOI `10.1016/j.biosystems.2025.105608`.
- I. Todd (2026), *BioSystems* **260**, 105704, DOI `10.1016/j.biosystems.2026.105704`.
- S. L. Vehrencamp (1983), *Animal Behaviour* **31**(3), 667–682, DOI `10.1016/s0003-3472(83)80222-x`.
- D. Wengrow & D. Graeber (2015), *J. R. Anthropol. Inst.* **21**(3), 597–619, DOI `10.1111/1467-9655.12247`.
