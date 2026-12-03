# Rewriting P, H1 and H2

The Lean names below are in `Unification.Premises`.

## P′ — Capacity forces a write

Readouts become records, and the registrar pays Landauer heat for its writes. The restoring-machine model supplies one restoring write per separated product. `Coherence.coherence_no_erasure` gives zero erasure charge for a cohering endomap. Sustaining the interior still requires free-energy flow.

**New.** A carrier has a finite interior and a tolerance partition on its shadow. A perturbation stream can supply any word over the chosen alphabet. When the shadow returns to its class representative, the interior alone carries the remaining distinctions. If there are more histories than interior states, two histories must leave the same state. That loss of a distinction is the write in this model.

`P'.forced` gives the collision for any policy's final interior map. `P'.rate` restates `Coherence.coherence_overflow_heat` together with the Shannon bound on retained entropy. The erased-bit floor is the number of steps times log₂ of the alphabet size, less log₂ of the interior size. Under the thermal encoding premise, the corresponding heat floor is this deficit times kᵦ times bath temperature times ln 2. `P'.rate_tendsto` gives the limit of the floor per step. `P'.eventually_rate` puts the realized heat per step above that limit minus any positive slack for sufficiently long windows.

**Premises.** The histories are uniformly distributed, the output register contains all the retained information in the encoding model, and the run satisfies the library's second-law inequality. The limit concerns the heat floor per step. Actual heat can be higher, and the bound gives neither a count of write events per step nor their timing.

## H1′ — A structure-preserving whole

**Old.** The Fourier–Galerkin law retains an active triad, and a separate Kolmogorov premise requires a finite record covering the Kolmogorov cell count. `GalerkinRank.galerkin_no_excess` and `GalerkinRank.galerkin_log_rank_div_log_cut` bound the ordinary Fourier–Galerkin rank relative to a cut and show that their growth exponents agree.

`H1'.borderRank_ge` and `H1'.record_gt_cut` take `Hinge.H1_zeitlin m flow` directly. This supplies m ≥ 2 and identifies the record as `flow.record`. The hinge gives a rectangular product restriction of the real matrix commutator. The rate and rank comparisons also assume that the ambient trilinear law contains the skew-Hermitian bracket `InfiniteWhole.zeitlinLaw (2 * m)` as a linear restriction.

**Proved.** `H1'.borderRank_ge` transfers the embedded product's lower bound of m² + 1 to the whole. `H1'.record_gt_cut` transfers it to the record size when the record is a budget for separated products, allowing pointwise limits. All three flattenings of the embedded matrix product have rank m² by `Whole.matrix_mul_flattening_ranks`. The record therefore exceeds each of those cuts.

For the record bound, its cells must support a separated representation up to the stated limit. A cut of the ambient whole needs its own upper bound of m². The comparison uses the block size m and these explicit rank hypotheses.

## H2′ — The code follows from overflow and heat minimization

`Hinge.H2Coherent` extends `Hinge.H2` with a sustained coherent interior, a finite code at overflow, and a feedback loop. The real-linear code and its shadow dimension bound come from `Hinge.H2`.

**New.** Compare encodings into the same finite carrier with full history erasure. Overflow makes every fitting encoding many-to-one. Keeping positive output entropy lowers the ideal heat charge compared with resetting all the history information.

`H2'.minimum` uses `P'.forced` and finds a heat-minimizing compressing encoding with positive retained entropy whenever the carrier has at least two states and is in overflow. `H2'.code_forced` gives the binary-register version and uses `Coherence.compress_cheaper` for the positive heat floor.

`H2'.code_at_first_overflow` supplies the witnesses for `Hinge.H2Coherent.encode`, `overflowRun`, `code_shorter_at_overflow` and `code_retains_entropy` when the binary register has positive bit length and fewer states than there are histories at first overflow. At `CodeOrigin.overflowStep`, these witnesses satisfy `CodeOrigin.CodePays`. The feedback fields separately require transition functions, shadow preservation, and injectivity of the joint interior–code evolution at overflow. The encoding model admits every map into the carrier and processes that attain equality in the second-law inequality. Physical attainability requires evidence about the carrier dynamics.

## Free will — Which merge occurs

The `FW` theorems are the new content. A fixed registered past can admit multiple equally cheap continuations whose next writes merge different histories.

**Proved.** `FW.not_which` constructs two optima with the same registered past, the same model heat, and a pair of histories merged by only one optimum. Even after ignoring output labels, `FW.no_selection_from_record` rules out a single function of the registered past that gives the merge relation for every optimum. `FW.no_self_record` shows that a nonempty interior cannot encode all combinations of its own state and at least two histories inside that same interior. `Metatime.metatime_necessary` gives a related silent-change result for continuous trajectories and registered clocks.

**Premises.** The two-choice result needs at least two carrier states, uniform histories and the same policy class as H2′. The self-record result assumes the full interior–history product is possible. The complete record cannot exist in that model. An independently specified selection law on the underlying state is still compatible with the two-choice result.

**Prior art.** `FW.no_self_record` is a finite counting form of a known limit. Breuer proved that no system can measure its own complete state exactly (T. Breuer, "The impossibility of accurate state self-measurements", *Philosophy of Science* 62 (1995) 197–214, doi:10.1086/289852). Wolpert proved that no physical inference device can infer every property of a universe containing it, and that two devices cannot each infer the other (D. H. Wolpert, "Physical limits of inference", *Physica D* 237 (2008) 1257–1281, doi:10.1016/j.physd.2008.03.040). The Lean statement is a machine-checked finite instance of that limit, not a new one. What is new here is `FW.not_which` and `FW.no_selection_from_record`: the record forces *that* a merge happens while leaving *which* merge undetermined by the registered past, at equal heat.

## Candidate physics claim — A structure-set rate law

`P'.excess` compares logarithmic heat rates under the rank and cut hypotheses. The number of equally likely whole input symbols per step must bound the whole's separated border rank from above. Each cut being compared must have at most m² equally likely input symbols per step. With a common step definition and bath, the whole then has a strictly higher limiting heat floor per step. A larger observed heat in the whole would require additional evidence, since a cut can dissipate more than its own floor.

To test the physical claim, specify the whole and its cuts, estimate their separated rank and flattening ranks at the same resolution, and measure the entropy of the incoming history blocks per step, including correlations across steps. Check whether the measured effective alphabets obey the calibrations and whether the carrier's accessible state count stays bounded across windows. Measure heat transferred to the bath at a common temperature, accounting for other dissipation, and compare the long-window lower envelopes across carrier sizes and across the whole and its cuts. A gap in algebraic rank by itself does not establish the required input entropy gap.
