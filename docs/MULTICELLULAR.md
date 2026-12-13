# Ontological Physics of Multicellular Life

This document explains the Lean 4 development in [`lean/mathlib/Unification/Multicellular/`](../lean/mathlib/Unification/Multicellular/) in plain English: what is proved, what is assumed, which biological readings are **CONJECTURE**, and where the formal theory stops.

All five modules compile under Lean 4 `v4.36.0` with Mathlib using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, and zero custom axioms.

---

## Core Idea

A multicellular organism is a high-dimensional coupled whole sustained by cells that each retain the private capacity to replicate. Holding the organism together requires two things: cellular restraint (cooperation across many coupled physiological axes) and physical surveillance capable of distinguishing cooperative multicellular dynamics from a single-axis replicator (cheater / cancer).

The same mathematical obstruction that governs `Whole/CutsVsWhole.lean` governs living tissues: **a low-dimensional cut or single-scale readout never determines a coupled high-dimensional whole.** When surveillance relies only on static low-dimensional surface markers, a single-axis cheater can masquerade behind them; when surveillance integrates coupled channels over extended contact time and interactive perturbation probes, faking becomes exponentially suppressed or resource-prohibitive — yet every computable complexity measure remains itself a finite readout and admits a fundamental **Honest Limit**.

---

## 1. What Is Proved

### Part 1 — Complexity Profiles ([`ComplexityProfile.lean`](../lean/mathlib/Unification/Multicellular/ComplexityProfile.lean))

* **Coarse-graining semigroup laws:** Non-overlapping block averaging `coarseGrain τ x` satisfies identity at scale `1` (`coarseGrain_one`), the exact semigroup tower law `coarseGrain τ₂ (coarseGrain τ₁ x) = coarseGrain (τ₁ * τ₂) x` (`coarseGrain_comp`), linearity (`coarseGrain_add`, `coarseGrain_sub`), and fixes constants at every positive scale (`coarseGrain_const`).
* **Sample Entropy and multiscale profiles:** Over shared template windows `i < j < N - m`, every `(m + 1)`-match is an `m`-match (`templateMatchCountA_le_B`), so `sampleEntropy N m r y` is always nonnegative (`sampleEntropy_nonneg`), strictly positive whenever `0 < A_{m+1} < B_m` (`sampleEntropy_pos_of_lt`), and identically `0` whenever all pairs lie within tolerance `r` (`sampleEntropy_eq_zero_of_all_close`).
* **Metronomic and periodic processes collapse at all scales:** Any `p`-periodic process stays `p`-periodic under coarse-graining (`periodic_coarseGrain_periodic`), cancels identically to its constant period mean whenever `p ∣ τ` (`periodic_coarseGrain_const_of_dvd`), emits at most `p` distinct length-`m` patterns at any horizon `N` (`periodic_distinct_patterns_le_period`), and has exact Sample Entropy `0` at every scale `τ ≥ 1` once `m ≥ p` (`periodic_sampleEntropy_zero_all_scales`).
* **Single-axis bounded-deviation processes collapse at coarse scales:** Any process hovering around a scalar target with bounded cumulative excursion `B` (`BoundedCumulativeDeviation`) contracts uniformly as `|coarseGrain τ x j - target| ≤ 2 * B / τ` (`bounded_cumulative_deviation_coarseGrain_bound`), driving `sampleEntropy` identically to `0` once `τ > 4 * B / r` and empirical dispersion below `(4 * B / τ)^2` (`single_axis_bounded_deviation_collapses_at_coarse_scales`). Uncorrelated per-step variation decays strictly as `σ² / τ → 0` (`uncorrelated_coarse_variance_decays`).
* **Cuts versus whole across scales — explicit link to `Whole.CutsVsWhole`:**
  * No single-scale statistic `s₀ : Fin S` (`S ≥ 2`, `k ≥ 2`) determines a multiscale complexity profile (`single_scale_cannot_determine_multiscale_profile`).
  * Two concrete length-8 processes (`alternatingReal` and `structuredReal`) have identical scale-1 mean (`1/2`) and dispersion (`1/4`), yet diverge strictly at scale `2` (dispersion `0` vs. `1/8`, `same_fine_distribution_different_coarse_profile`).
  * A rich multi-scale process (`richSampleReal`) retains strictly positive Sample Entropy at scale `τ = 2` while the periodic alternating process collapses to `0` (`rich_vs_single_axis_multiscale_separation`).
  * `multiscale_cuts_vs_whole_parallel` places single-scale underdetermination directly beside `Whole.matrix_mul_flattening_ranks`, `Whole.diag_law_flattening_ranks`, `Whole.cuts_do_not_fix_whole`, and `Whole.witness_not_limit_of_simultaneous_diagonal`.

### Part 2 — The Multicellular Contract ([`Contract.lean`](../lean/mathlib/Unification/Multicellular/Contract.lean))

* **Effective dimension and blindness of single-axis replicators:** Defining `effectiveDim U` as the number of axes `i : Fin n` to which `U : (Fin n → ℝ) → ℝ` is sensitive (`SensitiveOn`), every single-axis objective (`IsSingleAxis U i₀`, in particular `replicatorObjective`) has `effectiveDim = 1` (`single_axis_effectiveDim_eq_one`) and leaves all `n - 1` orthogonal collective axes completely unconstrained, able to drive any weighted collective homeostasis function to any value without changing `U` (`single_axis_blind_to_orthogonal_axes`).
* **Cooperation as restraint and fitness transfer:** In `MulticellularPayoff`, unchecked proliferation (`r = 1`) strictly maximizes cell-level private replication payoff while collapsing collective organism viability × fecundity (`orgScale * r * (1 - r)`) to `0`; restrained cooperation at `r = 1/2` uniquely maximizes collective organism fitness (`cooperation_is_restraint_dilemma`). Transferring fitness weight `λ` from cell to organism above the critical threshold `repBenefit / (repBenefit + orgScale)` shifts the cell's optimal proliferation strictly into the restrained interior `r*(λ) < 1` (`fitness_transfer_stabilizes_restraint`).
* **Cheater collapse vs. organism richness:** Coupling `replicatorObjective` with `ComplexityProfile` proves that the single-axis cheater has `effectiveDim = 1`, `n - 1` blind collective axes, and coarse-scale Sample Entropy collapse, while the rich multi-scale organismal witness retains strictly positive Sample Entropy at scale `τ = 2` (`cheater_profile_collapses_while_organism_rich`).
* **Marker masquerade vs. integrated surveillance:**
  * Any dimension check with threshold `τ ≥ 2` flags every single-axis replicator (`immune_check_flags_single_axis`) and clears any cooperative cellular state sensitive on at least `τ` axes (`immune_check_clears_complex_objective`).
  * Any contract enforced solely by self-controlled surface markers is evadable (`masquerade_possible_under_self_report`), and a cheater controlling an inhibitory surface ligand `pdL1 ≥ 0` can always suppress a linear single-shot activation score `complexitySignal - pdL1` strictly below threshold (`pdl1_checkpoint_evasion`).
  * Requiring a `BindingDimensionCert` (verified counterfactual perturbation responses across `τ` distinct axes) mathematically implies `τ ≤ effectiveDim U` (`certified_commitment_implies_effectiveDim_ge`), making masquerade impossible for any single-axis cheater (`masquerade_impossible_with_certified_signal`, `single_axis_cannot_forge_certificate`).
  * Surface markers (`markerReadout`) merge healthy and masquerading cheater targets that integrated surveillance (`synapseImmuneJudge`) separates, while adding independent synapse channels lowers the uncensored MSE readout floor (`markers_are_low_dim_record_of_synapse`).

### Part 3 — Surveillance as Physics ([`Surveillance.lean`](../lean/mathlib/Unification/Multicellular/Surveillance.lean))

* **Kinetic proofreading bounds:** In McKeithan's sequential chain with forward rate `kp > 0` and dissociation rates `0 ≤ koffTrue < koffFake`, each step multiplies the false-pass ratio by `(kp + koffTrue) / (kp + koffFake) < 1` (`proofreading_step_ratio_lt_one`), amplifying selectivity over `L` steps to `((kp + koffTrue) / (kp + koffFake)) ^ L` (`proofreading_error_ratio_eq`).
* **Contact length, channel count, and Landauer price:** Across `C` independent channels and `L` contact steps, `integratedError q C L = q ^ (C * L)` strictly decreases and vanishes below any `δ > 0` in both `L` and `C` (`integratedError_strictAnti_contactLength`, `integratedError_strictAnti_channels`, `integratedError_vanishes_in_length_and_channels`), bounds heterogeneous channel products (`heterogeneous_channels_bounded_by_max`), pairs with lower readout MSE (`multichannel_readout_mse_improves`), and under `Unification.Registration.Registrar` requires at least `(C * L) * k_B T ln 2` of dissipated heat to register `C * L` irreversible steps (`surveillance_registration_heat_ge_landauer`).
* **Static badge impossibility and inhibitory-marker evasion bound:** No time-invariant surface badge can pass an integrated dynamic check over `L ≥ 2` (`static_badge_cannot_pass_integrated_check`). Even if an inhibitory surface marker completely compromises `b < C` static channels, residual evasion is bounded by `q ^ ((C - b) * L) < 1`, strictly declining in `L` and driven below any `δ > 0` in finite contact time (`pdl1_evasion_bound_integrated`).
* **Interactive probing and faking cost:** Any fixed masquerade has `responseDiversity ≤ 1` and is caught at any threshold `τ ≥ 2` (`fixed_masquerade_detected`). Matching a complex target across `probes` forces an adaptive faker to maintain at least `responseDiversity target probes` distinct branches (`adaptive_faker_distinct_outputs_ge_diversity`), pushing faking cost `baseCost + branchCost * D` past any finite budget (`adaptive_faker_cost_grows_with_probe_diversity`). A partial faker covering `M < K` probes survives `rounds` independent challenges with probability at most `(M / K) ^ rounds → 0` (`partial_faker_survival_decays`).
* **Graceful degradation under `ε`-forgeable commitments / markers:** Under `EpsBinding` (`collisionProb ≤ ε`), summary forgery is bounded by `ε` (`eps_binding_forgery_bound`). Combining an `ε`-forgeable commitment/marker with independent interactive probing yields combined evasion `ε * pProbe`, which equals `0` at `ε = 0`, dominates both mechanisms individually on `[0, 1]`, degrades Lipschitz-continuously in `ε` with constant `pProbe`, falls back seamlessly to `(M / K) ^ rounds → 0` even at total failure `ε = 1` (`two_pillar_graceful_degradation`), and restores expected signalling separation under weak binding (`probing_restores_separation_under_weak_binding`).

### Part 4 — Ageing and Immunosenescence ([`Ageing.lean`](../lean/mathlib/Unification/Multicellular/Ageing.lean))

* **Single-scale blindness to multi-scale loss:** Two multi-scale profiles can agree identically on scale `0` while losing any prescribed complexity `Δ > 0` across coarser scales (`single_scale_marker_misses_multiscale_loss`).
* **Lagging markers.** For a strictly declining real trajectory `C`, set `M 0 = C 0` and `M (t + 1) = (1 - α) * M t + α * C (t + 1)` with `0 < α < 1`. At each `t ≥ 1`, `C t < M t`, heavier buffering widens this gap and a threshold lies strictly between the two values.
* **Fixed-window limitation.** With `S, N, m, r` fixed, bounded integer match counts determine each Sample Entropy value, so their sum over `S` scales has finite range and no trajectory can decline strictly at every natural time (`not_strictly_declining_processMultiscaleComplexity`). Consequently, the specialization `declining_process_marker_overestimates` is vacuous.
* **Weighted sum.** With `couplingWeight > 0` and `0 < δMarker < couplingWeight * δRes`, raising `markerFit` by `δMarker` and lowering `resilience` by `δRes` strictly decreases `markerFit + couplingWeight * resilience` (`treating_marker_at_expense_of_resilience_worsens_whole`). Interpreting the sum as health is a biological hypothesis. The inequality involves no lag or reference target.
* **Surveillance bounds.** Assume `D > 0`, `ρ² ≤ 1`, nonincreasing effector channel count, strictly decreasing healthy complexity and nondecreasing malignant complexity. The readout MSE floor weakly increases and the healthy-minus-malignant gap strictly shrinks (`immunosenescence_two_sided_degradation`). If channel count drops strictly, `L > 0` and `0 < q < 1`, the false-acceptance bound `q ^ (C * L)` strictly rises (`immunosenescence_degrades_proofreading_and_margin`). This leaves the actual false-acceptance rate undetermined.

### Part 5 — The Honest Limit Theorem ([`HonestLimit.lean`](../lean/mathlib/Unification/Multicellular/HonestLimit.lean))

* **PROVED — Any computable complexity measure is a readout and can be gamed:** Any computable finite-precision complexity measure `M : Ω → Fin k` (`k < |Ω|`) — and any finite battery of `m` measures with `k ^ m < |Ω|` — cannot determine an `OpaqueWhole Ω Val` (`honest_limit_complexity_measure_cannot_determine_whole`, `honest_limit_finite_battery_cannot_determine_whole`). There always exist distinct states `ωHealthy ≠ ωGamer` with identical complexity score `M.score ωGamer = M.score ωHealthy`, distinct whole values, and identical decisions under every `M`-only clearance rule (`honest_limit_measure_is_gameable`), so every autonomous readout-only rule errs on at least one of them (`strict_complexity_policy_errs_on_gamer`).
* **PROVED — Derived readout accuracy floor & dominance over autonomous low-D policies:** Because `k < |Ω|` forces at least one error, every autonomous policy `autonomousPolicy ∘ M.score` incurs uniform empirical error rate at least `1 / |Ω| > 0` against `W.eval` (`autonomous_low_dim_policy_error_ge_inv_card`), so an unreduced observer `W.eval` (error rate `0`) strictly beats every autonomous low-D policy in `combinedSystemLoss` for any positive error cost (`two_layer_dominates_autonomous_from_readout_limit`).
* **CONDITIONAL (premises `0 < betweenVar`, `eHighDimJudge < eLowDimAuto`) — Parametric two-layer loss monotonicity:** For an arbitrary imperfect Layer-2 judge with error `eHighDimJudge`, `two_layer_surveillance_dominates_single_layer` proves linear monotonicity of `combinedSystemLoss` conditional on the explicit fields `S.betweenVar_pos` and `S.judge_more_accurate` (`eHighDimJudge < eLowDimAuto`). `honest_limit_cuts_vs_whole` bundles readout non-determination, gaming existence, finite interior-capacity history collision (`Unification.Premises.P'.forced`), the algebraic cuts-versus-whole obstruction (`Whole.cuts_do_not_fix_whole`, `Whole.witness_not_limit_of_simultaneous_diagonal`), and that conditional two-layer inequality.

---

## 2. What Is Assumed and Verified Literature

Every physical or modelling assumption enters as an explicit structure field or theorem hypothesis, never as a global Lean postulate:

* Non-overlapping block averaging and Chebyshev `L∞` template matching on shared windows (`0 ≤ i < j < N - m`) for multiscale Sample Entropy.
* Quadratic viability × fecundity organism payoff (`MulticellularPayoff`) and coordinate-axis objective maps `U : (Fin n → ℝ) → ℝ`.
* Independent proofreading channels and probe rounds (`q ^ (C * L)`, `(M / K) ^ rounds`, `ε * pProbe`), additive per-branch faking cost, `Registrar.landauer` (`k_B T ln 2` per registered cell), and statistical `EpsBinding` (`collisionProb ≤ ε`).
* First-order exponential buffering for `bufferedMarker` and additive multi-scale aggregation across `Fin S`.

### Verified Literature References

* C. A. Aktipis, A. M. Boddy, G. Jansen, U. Hibner, M. E. Hochberg, C. C. Maley, and G. S. Wilkinson (2015), *"Cancer across the tree of life: cooperation and cheating in multicellularity,"* *Philosophical Transactions of the Royal Society B: Biological Sciences* **370**(1673), 20140219, doi `10.1098/rstb.2014.0219`.
* A. A. Cohen, L. Ferrucci, T. Fülöp, D. Gravel, N. Hao, A. Kriete, M. E. Levine, L. A. Lipsitz, M. G. M. Olde Rikkert, A. D. Rutenberg, N. Stroustrup, and R. Varadhan (2022), *"A complex systems approach to aging biology,"* *Nature Aging* **2**(7), 580–591, doi `10.1038/s43587-022-00252-6`.
* M. Costa, A. L. Goldberger, and C.-K. Peng (2002), *"Multiscale Entropy Analysis of Complex Physiologic Time Series,"* *Physical Review Letters* **89**(6), 068102, doi `10.1103/PhysRevLett.89.068102`.
* Y. Iwai, M. Ishida, Y. Tanaka, T. Okazaki, T. Honjo, and N. Minato (2002), *"Involvement of PD-L1 on tumor cells in the escape from host immune system and tumor immunotherapy by PD-L1 blockade,"* *Proceedings of the National Academy of Sciences* **99**(19), 12293–12297, doi `10.1073/pnas.192461099`.
* K. Kärre, H.-G. Ljunggren, G. Piontek, and R. Kiessling (1986), *"Selective rejection of H-2-deficient lymphoma variants suggests alternative immune defence strategy,"* *Nature* **319**(6055), 675–678, doi `10.1038/319675a0`.
* L. A. Lipsitz and A. L. Goldberger (1992), *"Loss of 'complexity' and aging: potential applications of fractals and chaos theory to senescence,"* *JAMA* **267**(13), 1806–1809, doi `10.1001/jama.1992.03480130122036`.
* B. Liu, W. Chen, B. D. Evavold, and C. Zhu (2014), *"Accumulation of dynamic catch bonds between TCR and agonist peptide-MHC triggers T cell signaling,"* *Cell* **157**(2), 357–368, doi `10.1016/j.cell.2014.02.053`.
* P. Matzinger (1994), *"Tolerance, danger, and the extended family,"* *Annual Review of Immunology* **12**, 991–1045, doi `10.1146/annurev.iy.12.040194.005015`.
* T. W. McKeithan (1995), *"Kinetic proofreading in T-cell receptor signal transduction,"* *Proceedings of the National Academy of Sciences* **92**(11), 5042–5046, doi `10.1073/pnas.92.11.5042`.
* R. E. Michod and D. Roze (2001), *"Cooperation and conflict in the evolution of multicellularity,"* *Heredity* **86**(1), 1–7, doi `10.1046/j.1365-2540.2001.00808.x`.
* R. E. Michod (2007), *"Evolution of individuality during the transition from unicellular to multicellular life,"* *Proceedings of the National Academy of Sciences* **104**(Suppl 1), 8613–8618, doi `10.1073/pnas.0701489104`.

---

## 3. Empirical Identifications (**CONJECTURE**)

Every identification linking a formal structure in `Unification.Multicellular.*` to real biology is recorded as `ClaimStatus.conjecture`, not a proved theorem:

* **CONJECTURE (`multiscaleEmpiricalStatus`):** Identifying physiological time series, healthy natural multi-scale variation, and senescence with `coarseGrain` and `multiscaleEntropyProfile`.
* **CONJECTURE (`multicellularContractEmpiricalStatus`):** Identifying evolutionary transitions to multicellularity, somatic restraint, fitness transfer, and tumour cheating with `MulticellularPayoff` and `replicatorObjective`.
* **CONJECTURE (`tCellComplexityHypothesisStatus`, `kineticProofreadingEmpiricalStatus`, `probingEmpiricalStatus`):** Identifying T-cell receptor kinetic proofreading, mechanosensing catch-bond probing, and immunological synapse integration with a multi-channel measurement of target cellular complexity beyond textbook peptide-MHC and PD-L1 surface markers.
* **CONJECTURE (`ageingEmpiricalStatus`)** Organismal ageing and clinical biomarker panels may exhibit declining complexity and buffered marker responses over an observation period.
* **CONJECTURE (`immunosenescenceTwoSidedStatus`):** Predicting that biological immunosenescence reflects simultaneous complexity loss on *both* sides of the immunological synapse — reduced multi-channel sensing capacity on aged effector cells and reduced multi-scale complexity on ageing host target cells.
* **CONJECTURE (`honestLimitEmpiricalStatus`):** Identifying real biological or physical complexity assays with finite-precision `ComputableComplexityMeasure` readouts.

---

## 4. Where the Formal Reading Stops

These proofs isolate structural obstructions and scaling bounds; they do not model molecular cell biology, tumour microenvironments, somatic mutation dynamics, thymic selection, MHC polymorphism, epigenetic clocks, stochastic tipping-point bifurcations, or clinical oncology and geriatrics. In particular, the **Honest Limit Theorem** proves that no computable complexity metric or finite battery of metrics can ever close an unreduced high-dimensional whole — the formal theory stops precisely where finite readouts end.
