# Objections and Answers

Record of objections raised against *Why a Warm Living System Requires a Quantum Description: Wholes, Records and the Exponent Nine Fourths* (the companion paper), with self-contained answers and pointers to the manuscript, the companion note (`note/note.tex`), Lean 4 proofs (`lean/core/` and `lean/mathlib/Whole/`), exact-arithmetic Rust checks (`rust/src/`), and published sources.

**Status convention.** Throughout this file, *machine-checked* is used only where a named Lean 4 theorem verifies that exact statement with zero `sorry`, zero `admit`, zero `native_decide`, and no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`. Everything else is labelled explicitly as *hand proof*, *exact Rust check*, *external input*, *premise*, *hypothesis*, or *reading*.

---

### 1. The record size $\mathrm{Re}^{9/4}$ is just the textbook count of $(L/\eta)^3$ resolved cells, a bank of independent channels.

**Answer.** That is the textbook Kolmogorov count, and it gives the size of the record while saying nothing about why that size equals the cost of multiplying two square tables of side $\mathrm{Re}$. Under K41 scaling and $\omega = 9/4$, Proposition `prop:record` shows that the equal-time three-dimensional Navier–Stokes vertex has rank and cut ranks $\Theta(\mathrm{Re}^{9/4})$ and contains square matrix multiplication of exact maximal side $\mathrm{Re}^{1+o(1)}$, so $\mathrm{Re}^{9/4}$ is simultaneously the separated-product cost of a side-$\mathrm{Re}$ relational whole. Nor are the cells of a turbulent fluid a bank of independent channels: pressure is nonlocal in an incompressible flow and couples every point to every other, and direct numerical simulations show that small scales beyond a cutoff $k_c\eta \approx 0.15$–$0.2$ are dynamically slaved to the large-scale history (Lalescu, Meneveau and Eyink, arXiv:1212.1844). The paper therefore does not rest on the cell count alone. The deciding property is the finite room-of-parts commutator test (`thm:test`), which vanishes identically on every bank of $c$ independent channels $D_c$ (and its border-rank closure) and is nonzero on $T_2$ and any relational whole containing it.

**Where.**
- the companion paper: `eq:k41`, `prop:record`, `hyp:3dwhole`, `thm:test`, Section 4 (`sec:turbulence`, "What is not proved"), Section 8 (`sec:limits`, items 1 and 3).
- `note/note.tex`: Section 5 (`sec:open`).
- Lean 4: `lean/core/Chain.lean` (`s5_kolmogorov_exponents`, `s6_conditional_whole_cost`, `s6_canonical_conclusion`); `lean/core/WholeAndCuts.lean` (`T2_and_D4_equal_cut_ranks`, `mulTensor_nonzero_slice_rank_ge_n`, `T2_not_rank_le_four`, `T2_not_restriction_equiv_D4`).
- Rust: `rust/src/whole.rs` (`exact_cuts_do_not_fix_whole`, `exact_pass_t_torus_m1_and_m3`), `rust/src/chain.rs` (`s1_s2_cuts_vs_whole`, `s6_conditional_chain_assembly`).
- Sources: Kolmogorov (1941/1991, DOI:10.1098/rspa.1991.0075); Frisch (1995, DOI:10.1017/CBO9781139170666); Lalescu, Meneveau and Eyink (2013, arXiv:1212.1844, DOI:10.1103/PhysRevLett.110.084102); Strassen (1983, DOI:10.1016/0024-3795(83)80041-X); Landsberg and Michałek (2015, arXiv:1504.03732).

---

### 2. Failing a cut-sized factorisation does not exclude every classical description, since Strassen's seven products are an ordinary classical computation.

**Answer.** The claim concerns registering an unclocked coupled whole in measured time, not computing a tensor on a clocked classical machine. A classical computer has a central clock that schedules additions, intermediate buffers, and multiplications sequentially; imposing such a clock on a warm coupled system removes the unclocked regime and alters the interior. Strassen's algorithm still needs $7 > 4$ separated scalar products for $T_2$, and asymptotically $n^{9/4+o(1)}$ against $n^2$ per cut—a shared label strictly larger than every cut and belonging to no individual part. In the five-step argument of Section 5 (`sec:qm`), step 2 (`thm:cuts`) proves that no cut-sized diagonal law $D_{n^2}$ reproduces $T_n$, step 3 (`thm:openai`) proves the minimal shared-label size is $n^{9/4+o(1)}$ and states explicitly as a **Premise** that each separated product in $D_r$ corresponds to one registered event in time, and step 4 (`thm:clock`) shows why an unclocked interior cannot hold that label on a shared clock. Classical clocked computation is never denied; what is excluded under the stated premises is a part-by-part classical description of an unclocked whole in measured time.

**Where.**
- the companion paper: `thm:cuts`, `thm:openai`, `thm:clock`, `read:metatime`, Section 2 (`sec:cuts`), Section 5 (`sec:qm`, five-step argument, steps 2–5).
- Lean 4: `lean/core/Chain.lean` (`s2_D4_rank_le_four`, `s2_T2_not_rank_le_four`, `s2_T2_not_restriction_of_D4`, `s3_strassen_length`, `s3_strassen_reproduces`, `s3_recursion_counts_strict`); `lean/core/WholeAndCuts.lean` (`T2_not_rank_le_four`, `T2_not_restriction_equiv_D4`, `syllogism_lower_bound`).
- Rust: `rust/src/chain.rs` (`s1_s2_cuts_vs_whole`, `s3_strassen_and_naive_records`), `rust/src/whole.rs` (`exact_cuts_do_not_fix_whole`).
- Sources: Strassen (1969, DOI:10.1007/BF02165411); Winograd (1971, DOI:10.1016/0024-3795(71)90009-7); Bürgisser, Clausen and Shokrollahi (1997, DOI:10.1007/978-3-662-03338-8); Todd (2025, DOI:10.1016/j.biosystems.2025.105632).

---

### 3. The Clock Theorem assumes more than "no central clock", including three independently variable pair arrays, equal weights, simultaneous relabelling, and a trilinear law.

**Answer.** Every one of those assumptions is listed explicitly in the statement of `thm:clock` (Section 3, `sec:clocks`), and the same section proves their sharpness by counterexample. Specifically, `thm:clock` assumes: (i) $n \ge 3$ parts carrying pairwise relational content in three complex $n\times n$ arrays $X, Y, Z$ coupled by a trilinear law; (ii) independent clock-origin shifts $X_{ij} \mapsto e^{\mathrm{i}(s_i - s_j)} X_{ij}$ with equal weight $(1,1,1)$ across all three legs together with simultaneous relabelling of part labels ($T^n \rtimes S_n$, hypothesis H1); (iii) either vanishing self-terms ($X_{ii}=Y_{ii}=Z_{ii}=0$) or a nonzero closed-triangle coefficient (hypothesis H2); and (iv) independent variability of pair entries across the three legs (hypothesis H3). Two machine-checked counterexamples and a negative control establish why each boundary is necessary: local ticks inside isolated cells leave the diagonal tensor $D_{Mq}$ invariant with zero excess; factorised single-part timestamp differences $X_{ij} = u_i \bar{u}_j$ collapse the triangle sum to three scalar products; and unequal leg weights $(1,1,-2)$ admit the off-diagonal pointwise product $\sum_{i\neq j} X_{ij} Y_{ij} Z_{ij}$ with zero excess. Equally important, the paper never claims that a central clock forces the triangle law to vanish or that a common-clock state has zero excess. Adding a central clock removes the gauge forcing and *permits* zero-excess pointwise laws, while counterexamples in both directions show that excess belongs to the interaction law acting across variable pair arrays rather than to whether a single state admits a common clock.

**Where.**
- the companion paper: `thm:clock` (hypotheses H1–H3 and parts a–d), `tab:orbits`, Section 3 (`sec:clocks`, "Why all three hypotheses are necessary: two counterexamples" and "Excess belongs to the law, separate from single-state common clocks").
- Lean 4: `lean/core/ClockTheorem.lean` (`phaseShift_eq_dot_weight`, `gauge_invariant_iff_weight_zero`, `offDiag_balanced_iff_triangles`, `countBalanced_formula`, `countOffDiagBalanced_formula`, `orbits_eq_sixteen`, `block_restriction_trianglePlus`, `block_restriction_non_trianglePlus_zero`, `counterexample1_invariant`, `counterexample1_is_diagonal_tensor`, `counterexample2_rank_one_factorises_rat`); `lean/core/Chain.lean` (`s4_common_clock_iff_triangles_close`, `s4_triangleSum_factorises_outer`, `s4_triangleSum_factorises_clocks`).
- Rust: `rust/src/clocks.rs` (`exact_gauge_criterion_counts_and_16_orbits`, `exact_block_restriction_isolates_matmul`, `exact_counterexample1_cyclic_cells_diagonal`, `exact_counterexample2_rank_one_factorises`, including the unequal-weight $(1,1,-2)$ negative control).

---

### 4. The diagonal law $D_r$ is a GHZ state, which is quantum-entangled, so calling it a classical label is wrong.

**Answer.** Both descriptions hold at different levels, and the paper states both explicitly (Section 2, `sec:cuts`; Section 5, `sec:qm`, step 3). Held coherently as a tripartite quantum state over $\mathbb{C}$, $D_r = \sum_{s=1}^r e_s \otimes e_s \otimes e_s$ is the $r$-level Greenberger–Horne–Zeilinger state $\mathrm{GHZ}_r$; read out in the computational basis, it is a single classical label $s \in \{1,\dots,r\}$ broadcast identically to all three parties. By the theorem of Chitambar, Duan and Shi (2008), convertibility between tripartite pure quantum states under stochastic local operations and classical communication (SLOCC) is mathematically identical to linear restriction of tensors. Under that equivalence, $T_n$ is a closed triangle of three bipartite EPR pairs of dimension $n$, every single-party cut of $T_n$ has rank $n^2$ matching $D_{n^2}$, yet $T_n \npreceq D_{n^2}$ for $n \ge 2$ and preparing $T_n$ from $D_r$ asymptotically requires $r = n^{\omega+o(1)} = n^{9/4+o(1)}$. Whether $D_r$ is read as a coherent GHZ resource under SLOCC or as a broadcast classical label in a separated record, the $1/4$ excess is the exact same algebraic obstruction.

**Where.**
- the companion paper: `eq:Tn`, `thm:cuts`, `thm:openai`, Section 2 (`sec:cuts`, "Matrix multiplication is a triangle of entangled pairs"), Section 5 (`sec:qm`, step 3).
- Lean 4: `lean/core/WholeAndCuts.lean` (`T2_and_D4_equal_cut_ranks`, `D4_has_rank_one_slices`, `T2_no_rank_one_slice_any_mode`, `T2_not_restriction_equiv_D4`); `lean/core/Chain.lean` (`s1_same_cut_ranks_T2_D4`, `s2_T2_not_restriction_of_D4`).
- Rust: `rust/src/whole.rs` (`exact_cuts_do_not_fix_whole`).
- Sources: Chitambar, Duan and Shi (2008, DOI:10.1103/PhysRevLett.101.140502, arXiv:0805.2977); OpenAI (24 November 2026).

---

### 5. The biological Reynolds number $\mathrm{Re}_{\mathrm{bio}}$ is undefined, so a $9/4$ prediction in tissue cannot be tested.

**Answer.** Eliminating the unobserved side $n$ removes $\mathrm{Re}_{\mathrm{bio}}$ completely and leaves a parameter-free scaling law on measured response tables. For a relational whole of side $n$, the largest single-cut flattening rank scales as $c \sim n^2$ and the minimal separated-product size scales as $r \sim n^{9/4}$, so $r \sim c^{9/8}$. Independent channels (or a rigidly clocked tissue) obey $r = c$ (exponent $1$), whereas an unclocked whole obeys $r \sim c^{9/8}$ across tissue sizes. Both $c$ and $r$ are computed directly from a measured three-way response table without defining $\mathrm{Re}_{\mathrm{bio}}$. At any single tissue size, `thm:test` already certifies $r > c$ in $O(c^3)$ arithmetic without fitting a scaling exponent at all.

**Where.**
- the companion paper: `def:excess`, `thm:test`, `hyp:bio-scaling` (Section 6, `sec:life`), Section 8 (`sec:limits`, items 4 and 8).
- Lean 4: `lean/core/ClockTheorem.lean` (`slot_cost_exponents`, `slot_pairs_excess`).
- Rust: `rust/src/clocks.rs` (`exact_slot_arithmetic_identities`).

---

### 6. The paper gives no worked biological experiment.

**Answer.** This is a theoretical physics paper published in *BioSystems* as a Hypothesis/Theory article, not an experimental protocol paper. It states the exact algebraic test (`thm:test`), the parameter-free scaling prediction $r \sim c^{9/8}$ against $r = c$ (`hyp:bio-scaling`), and the decisive open result that would settle the thesis (Section 8, `sec:limits`, item 4: a physically selected response whose side, largest cut, and separated-product size scale as $n \sim \mathrm{Re}$, $c \sim \mathrm{Re}^2$, and $r \sim \mathrm{Re}^{9/4}$ in turbulence, or $r \sim c^{9/8}$ in tissue). Choosing a specific optical dye, actuator, perturbation schedule, and noise-floor estimator belongs to an empirical follow-up rather than the theoretical paper itself.

**Where.**
- the companion paper: `thm:test`, `hyp:pacemaker`, `hyp:bio-scaling`, Section 8 (`sec:limits`, items 1, 4, and 8).
- Sources: Levin (2014, DOI:10.1091/mbc.e13-12-0708); Levin (2021, DOI:10.1016/j.cell.2021.02.034).

---|---|---|---|
| 1 | $X, Y, Z$: pair arrays on $n$ parts | $X_{ij}$: gap-junctional transfer $j \to i$ (amplitude, lag); $Y_{jk}$: current between $k$ and $j$; $Z_{ki}$: dye signal at $i$ against $k$ | Assumed: linear response takes closed-triangle form; loops stay open ($X_{ij} \neq u_i \bar{u}_j$) |
| 2 | Three slices, $M_0$ invertible | $M_0$: baseline; $M_1$: $P_1$ depolarises chosen pairs; $M_2$: $P_2$ hyperpolarises disjoint pairs | Independent amplitude, sites, duration; superposition checked |
| 3 | Trilinear response table | Voltage-dye readout across sites at fixed delay $\tau$ for $c$ drive pairs | Assumed: linear small-signal regime; $\tau$ after spread and before relaxation |
| 4 | Cut $c$, separated size $r$, $S \neq 0$ (`thm:test`) | Graded perturbation family gives drive $\times$ readout $\times$ state table; $c$ = max flattening rank; $r$ = minimal CP terms to noise floor; $S$ on 3 slices at $c$ | Assumed: CP fit equals border rank; trial-shuffled null; condition number of $M_0$ reported |
| 5 | Central clock removes excess | Same tissue under rigid pacing (periodic global voltage excursion) | `hyp:bio-scaling`: unpaced $r \sim c^{9/8}$; paced $r = c$, $S = 0$ |

**Open `[CITE]` gaps in the sketch.**
- Optogenetic or ionophore actuator depolarising and hyperpolarising chosen cell pairs in a developing tissue.
- Membrane-voltage dye imaging across a tissue at single-cell resolution.
- Direct measurements showing voltage-gated gap-junctional transfer is path-dependent around tissue loops.
- CP tensor decomposition rank selection for noisy three-way biological response tables.
- Singular-value noise-floor thresholding for noisy empirical response matrices.
- Patterned global actuation or voltage clamp providing rigid pacing across a whole tissue.

---

### 7. Direct numerical simulation measured turbulent attractor dimension growing as $\mathrm{Re}^{2.35}$, not $\mathrm{Re}^{9/4}$.

**Answer.** Berera and Clark (arXiv:1909.03525) directly counted positive Lyapunov exponents in forced isotropic direct numerical simulation over integral Reynolds numbers $\mathrm{Re} \approx 50$–$212$ and fitted $N_+ = (0.008 \pm 0.002)\,\mathrm{Re}^{2.35 \pm 0.05}$, inferring the same slope for the Kaplan–Yorke dimension. That quantity counts unstable tangent directions of an attractor over a modest $\mathrm{Re}$ range; it is a different object from the separated-product record of a dynamically selected three-way response. The fitted slope $2.35 \pm 0.05$ lies within two standard errors of $9/4 = 2.25$ and well above $2$, while another low-$\mathrm{Re}$ DNS study (Hassanaly and Raman, arXiv:1910.11804) fits Kaplan–Yorke dimension against $L_{\mathrm{box}}/\eta$ and, after K41 conversion, yields $\mathrm{Re}$ slopes below $9/4$ ($2.10 \pm 0.07$ over four runs; $1.76 \pm 0.04$ over the three directly resolved runs). As audited in the author's private derivation notes, no published measurement supports a free state count of $\mathrm{Re}^2$, and `whole.tex` explicitly lists a measured free-degree-of-freedom scaling of $\mathrm{Re}^{9/4}$ with no pairwise tying down to $\mathrm{Re}^2$ as a direct falsifier of `hyp:3dwhole` (Section 8, item 1). At the same time, the response test (`thm:test` and Section 8 item 4) can test $c \sim \mathrm{Re}^2$ against $r \sim \mathrm{Re}^{9/4}$ on a dynamically selected observable without requiring every state coordinate of the flow to enter that observable.

**Where.**
- the companion paper: `hyp:3dwhole`, `thm:test`, Section 8 (`sec:limits`, items 1, 2, and 4).
- Sources: Berera and Clark (2019, arXiv:1909.03525); Hassanaly and Raman (2019, arXiv:1910.11804); Constantin, Foias, Manley and Temam (1985, DOI:10.1017/S0022112085000209); Gibbon and Titi (1997, DOI:10.1088/0951-7715/10/1/007); Tran (2009, arXiv:0912.2000).

---

### 8. Treating blow-up time $s = -\log(T - t)$ as a slowing of time is merely a change of variables.

**Answer.** The paper labels that claim explicitly as a **Reading** (`read:blowup-time`, "Blow-up and the slowing of registered time; author's reading"), never as a theorem proved from the Navier–Stokes equations. Its premise is physical: time is counted by registrable change, so forcing structure into smaller and smaller scales below what can be registered slows registered time as a fundamental property of the universe. In self-similar blow-up approaching laboratory time $T$, the internal coordinate $s = -\log(T - t)$ diverges as $t \to T$; `read:blowup-time` explicitly distinguishes the two clocks, noting that in laboratory time $t$ small eddies turn faster as scales shrink. Section 8 (`sec:limits`, item 7) states plainly that the recent blow-up results (OpenAI 2026; Lei and Ren 2026; Bouzekri 2026; and the incomplete unforced claim of Alpöge and Buckmaster 2026) are consistent with this reading and do not establish it. The mathematical point drawn from forced blow-up is separate and stated directly: smooth classical solutions of the forced three-dimensional viscous equations can cease to exist in finite time.

**Where.**
- the companion paper: Section 4.4 (`subsec:blowup`), `read:local-re`, `read:blowup-time`, Section 8 (`sec:limits`, item 7).
- Sources: OpenAI (8 September 2026, forced Navier–Stokes blow-up release); Lei and Ren (2026, arXiv:2609.35406, arXiv:2611.06869, arXiv:2611.41379); Bouzekri (2026, arXiv:2611.31565); Alpöge and Buckmaster (20 November 2026, unforced blow-up claim, incomplete at posting); Caffarelli, Kohn and Nirenberg (1982, DOI:10.1002/cpa.3160350604).

---

### 9. Unrestricted equal-time three-dimensional vertices and stationary lag kernels have zero excess, which undermines the thesis.

**Answer.** Zero excess in an equal-time cell count is exactly what a spacetime record looks like once an upstream whole has been written out in space and time. In the paper's architecture, the relational whole and its multiplication live upstream of four-dimensional spacetime, while space and time hold only the recorded cells (`hyp:3dwhole`, `read:metatime`). Section 4 (`sec:turbulence`, "What is not proved") states all three negative results on spacetime records explicitly as part of the paper's design: (i) the unrestricted equal-time Navier–Stokes vertex $F_{\mathrm{Re}}$ (`prop:record`) and the projected Lie bracket $P_N[u,v]$ on $T^3$ and $S^3$ have cuts and tensor rank both $\Theta(\mathrm{Re}^{9/4})$, giving zero excess; (ii) a stationary scalar Toeplitz lag kernel over $\mathrm{Re}$ turnover intervals has rank and cut both $\Theta(\mathrm{Re})$, giving zero excess; and (iii) no Zeitlin-type matrix model is known for general unrestricted three-dimensional Euler flow, alongside Lecomte and Roger's (1996) formal rigidity theorem. Seeing zero excess on unrestricted equal-time cells confirms that equal-time snapshots sit on the record side of the cut; it does not undermine an upstream whole, which is tested by the record size (`prop:record`) and by whether dynamically selected responses fail the room-of-parts test (`thm:test`).

**Where.**
- the companion paper: `prop:record`, `hyp:3dwhole`, `thm:test`, Section 4 (`sec:turbulence`, "What is not proved"), Section 8 (`sec:limits`, items 3 and 4).
- `note/note.tex`: Section 5 (`sec:open`).
- Lean 4: `lean/core/ThreeD.lean` (`threed_cell_and_cut_exponents`, `threed_group_conv_fails_at_nine_fourths`, `threed_group_conv_gap_general`).
- Rust: `rust/src/threed.rs` (`threed_item4_exponents_and_failing_convolution_route`), `rust/src/whole.rs` (`exact_pass_t_torus_m1_and_m3`).
- Sources: Lecomte and Roger (1996, DOI:10.4310/jdg/1214459220).

---

### 10. The $9/4$ match between matrix multiplication and turbulence is numerology, or the denominator $4$ comes from four-dimensional spacetime.

**Answer.** The denominator $4$ does not come from four-dimensional spacetime, and the paper never derives it from spacetime dimension. Per Section 7 (`sec:threeD`) and Section 2 (`sec:cuts`), $9/4$ is three links of $3/4$ in both settings: three symmetric pairwise wires of length $3/4$ (arms $3/8$) at tripod contact in OpenAI's spectral geometry (`thm:openai`), and three spatial directions each resolved at $L/\eta \asymp \mathrm{Re}^{3/4}$ under K41 (`eq:k41`). Proposition `prop:aniso` (`note.tex`, `prop:pen`) tests the match across the full rectangular family: the rectangular matrix exponent $\omega(x,y,z)$ equals the anisotropic K41 cell exponent $\frac{3}{4}(x+y+z)$ plus a nonnegative penalty that vanishes if and only if $x = y = z$, so unequally stretched boxes break the match. Proposition `prop:record` further shows that under K41 and $\omega = 9/4$ the equal-time Navier–Stokes vertex hosts square matrix multiplication of exact maximal side $\mathrm{Re}^{1+o(1)}$, and `prop:viscsync` records the conditional tripod-contact equivalence $h = 1/3 \iff 4\kappa/3 = 1$. Because agreement on a single isotropic ray does not by itself separate an optimum from a coincidence (`note.tex`, `sec:open`), the physical bridge is stated explicitly as `hyp:3dwhole` and subjected to the falsifiers of `thm:test` and Section 8 item 4.

**Where.**
- the companion paper: `thm:openai`, `eq:k41`, `prop:record`, `prop:aniso`, `prop:viscsync`, `hyp:3dwhole`, Section 7 (`sec:threeD`), Section 8 (`sec:limits`, items 3 and 4).
- `note/note.tex`: `prop:pen`, Section 5 (`sec:open`).
- Lean 4: `lean/core/WholeAndCuts.lean` (`tripod_amhm_ge`, `tripod_amhm_eq_iff`, `tripod_price_three_eighths`, `tripod_three_eighths_wires`, `rectExponent_ge_extremal`, `rectExponent_eq_extremal_iff`); `lean/core/NineFourths.lean` (`penalty_identity`, `penalty_nonneg`, `penalty_eq_zero_iff`, `tripod_optimal_wires`, `tripod_optimal_price`); `lean/core/Chain.lean` (`s5_tripod_contact_iff_kolmogorov`).
- Rust: `rust/src/whole.rs` (`exact_tripod_amhm_and_instances`, `exact_rectangular_law_and_extremal_comparison`), `rust/src/tripod.rs` (`exact_tripod_identities_grid_and_controls`), `rust/src/chain.rs` (`s5_viscosity_kolmogorov_and_tripod_contact`).
- Sources: OpenAI (24 November 2026); Kolmogorov (1941/1991, DOI:10.1098/rspa.1991.0075).

---

### 11. The exponent $\omega = 9/4$ comes from a recent unrefereed preprint, so relying on it is premature.

**Answer.** The paper states the exact status of $\omega = 9/4$ plainly in Section 8 (`sec:limits`, item 5) and treats it as an established external input. OpenAI released its preprint *The matrix multiplication exponent is nine fourths* on 24 November 2026 accompanied by a Lean 4 formalisation (`https://github.com/openai/math`) that formalises $\omega = 9/4$, the dual exponent $\alpha = 1/2$, and the rectangular exponent formula `eq:rect` used in `prop:aniso` (while noting in `lean/docs/379.md` that the finite circuit bound $\lceil n^{9/4}/2\rceil$ was not yet formalised). Since 16 December 2026 the lower bound over ℝ also has our own Lean proof (`separatedOmega_real`, `omegaNineFourths`). That proof was in this repository's main library until 23 December 2026 ([`OmegaNetworks/Closed.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2026-12-23/lean/mathlib/Unification/OmegaNetworks/Closed.lean) at the tag `before-slimming-2026-12-23`) and now lives in the private workshop repository, so in this repository the bound is a named input (docs/EXTERNAL_RESULTS.md). Independently, Amanov, van den Berg and Zuiddam (arXiv:2610.30054) give an exposition of the polynomial method extending the upper bound to every field. Moreover, the structural theorems proved in this repository—cuts versus wholes (`thm:cuts`), the Clock Theorem (`thm:clock`), and the Zeitlin, axisymmetric, and symmetric three-dimensional matrix-fluid lower bounds (`thm:zeitlin`, `thm:axisym`, `thm:3dsym`; `note.tex`, `thm:A`, `prop:axi`, `prop:half`)—are proved unconditionally in terms of $\omega$ with excess $\omega - 2$; taking $\omega = 9/4$ fixes that excess at $1/4$ and fixes the side limit in `prop:record` at $9/(4\omega) = 1$.

**Where.**
- the companion paper: `thm:openai`, `prop:record`, `prop:aniso`, Section 8 (`sec:limits`, item 5).
- `note/note.tex`: `thm:A`, `cor:A`, `eq:rect`, `prop:pen`, Section 5 (`sec:open`), Section 6 (`sec:checks`).
- Sources: OpenAI (24 November 2026, Lean 4 proof, `https://github.com/openai/math`, including `lean/docs/379.md`); Amanov, van den Berg and Zuiddam (2026, arXiv:2610.30054).

---

### 12. It is unclear how much of the paper is actually machine-checked versus proved by hand, assumed as a premise, or offered as a reading.

**Answer.** Every mathematical claim in `whole.tex` is tagged explicitly, and the companion repository separates machine-checked algebra from hand analysis and physical premises. The verification suite comprises 172 audited theorems in pure core Lean 4 (`lean/core/`: `NineFourths.lean`, `WholeAndCuts.lean`, `ClockTheorem.lean`, `Chain.lean`, `ThreeD.lean`), 69 audited theorems in Lean 4 with Mathlib (`lean/mathlib/Whole/`: `Smoke.lean`, `BlockMul.lean`, `NoPointwiseLaw.lean`, `FirstOrderLaw.lean`, `HigherOrder.lean`, `Bracket.lean`, `CutsVsWhole.lean`, `SeparatingTest.lean`), and 64 exact-arithmetic unit tests in Rust (`rust/src/`), all passing with zero `sorry`, zero `admit`, zero `native_decide`, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The table below maps each result in `whole.tex` to its exact verification status, followed by the two mathematical steps that cannot be machine-checked with today's library.

| Result in `whole.tex` | Status | Lean 4 theorems / Rust checks / source of hand proof |
|---|---|---|
| `thm:cuts` (Cuts do not fix the whole; $T_n$ vs $D_{n^2}$) | **Machine-checked** for every $n$ and every field: equal cut ranks, slice ranks at least $n$, rank-one diagonal slices, and no linear $P, Q, R$ with $AB = R(P(A) \circ Q(B))$ | `lean/mathlib/Whole/CutsVsWhole.lean`: `cuts_do_not_fix_whole`, `matrix_mul_flattening_ranks`, `diag_law_flattening_ranks`, `matLeftMul_rank_ge`, `matRightMul_rank_ge`, `matTraceSlice_rank_ge`, `diagLaw_single_rank`. `lean/core/WholeAndCuts.lean`: `T2_and_D4_equal_cut_ranks`, `D4_has_rank_one_slices`, `mulTensor_nonzero_slice_rank_ge_n`, `T2_no_rank_one_slice_any_mode`, `T2_not_rank_le_four`, `T2_not_restriction_equiv_D4`. `lean/core/Chain.lean`: `s1_same_cut_ranks_T2_D4`, `s1_different_wholes_slices`, `s2_D4_rank_le_four`, `s2_T2_not_rank_le_four`, `s2_T2_not_restriction_of_D4`, `s3_naive_reproduces`, `s3_strassen_reproduces`, `s3_recursion_counts_strict`. Rust: `rust/src/whole.rs`, `rust/src/chain.rs`. |
| `thm:openai` ($\omega = 9/4$, excess $1/4$) | **External input** in `lean/core` (OpenAI, Lean 4 proof; Amanov–van den Berg–Zuiddam); **named input** in `lean/mathlib`; our own Lean proof of the lower bound over ℝ is in the workshop repository (readable at [`OmegaNetworks/Closed.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2026-12-23/lean/mathlib/Unification/OmegaNetworks/Closed.lean), tag `before-slimming-2026-12-23`); tripod AM–HM and rational arithmetic **Machine-checked** here | External: OpenAI (24 Nov 2026); arXiv:2610.30054. `lean/core/WholeAndCuts.lean`: `tripod_amhm_ge`, `tripod_amhm_eq_iff`, `tripod_price_three_eighths`, `tripod_three_eighths_wires`. `lean/core/NineFourths.lean`: `tripod_amhm`, `tripod_optimal_wires`, `tripod_optimal_price`. Rust: `rust/src/whole.rs`, `rust/src/tripod.rs`. |
| `thm:clock` (Clock Theorem: gauge rule, counts, 16 orbits, $T_{\lfloor n/3\rfloor}$ block restriction, both counterexamples, all-distinct loop identity, common-clock equivalence) | **Machine-checked** for arbitrary $n$; asymptotic rank $n^{9/4+o(1)}$ and excess $1/4$ conditional on `thm:openai` | `lean/core/ClockTheorem.lean`: `gauge_invariant_iff_weight_zero`, `offDiag_balanced_iff_triangles`, `countBalanced_formula`, `countOffDiagBalanced_formula`, `orbits_eq_sixteen`, `block_restriction_trianglePlus`, `block_restriction_triangleMinus_zero`, `block_restriction_non_trianglePlus_zero`, `block_restriction_swapped_isolates_triangleMinus`, `counterexample1_invariant`, `counterexample1_is_diagonal_tensor`, `counterexample2_rank_one_factorises_rat`, `distinctLoopD_entrywise_identity`. `lean/core/Chain.lean`: `s4_common_clock_iff_triangles_close`, `s4_triangle_product_one_iff_triangles_close`, `s4_triangleSum_factorises_outer`, `s4_triangleSum_factorises_clocks`, `s4_nonflat_example_n3`. `lean/core/WholeAndCuts.lean`: `syllogism_lower_bound`, `rankDecomp_pullback_exact`. `lean/mathlib/Whole/BlockMul.lean`: `triangle_conjugation`, `triangle_diagonal`, `triangle_permutation`. Rust: `rust/src/clocks.rs`, `rust/src/chain.rs`. |
| `thm:zeitlin` (2D Zeitlin matrix fluid, side $\lfloor N/3\rfloor$ and $\lfloor N/2\rfloor$, exponent $\omega$) | **Hand proof** (`note.tex`: `lem:blocks`, `lem:lift`, `thm:A`, `prop:half`); algebraic lift and block commutator steps **Machine-checked** | `lean/core/NineFourths.lean`: `lift_block`, `lift_product`, `lift_one_evaluation`. `lean/core/WholeAndCuts.lean`: `block_comm_12_23`, `commLaw_contains_matMul`, `commLaw_lower_bound`. Rust: `rust/src/checks.rs`, `rust/src/torus_k2.rs`, `rust/src/half_local.rs`, `rust/src/half_zeitlin.rs`, `rust/src/half_basis.rs`. |
| `thm:axisym` (Axisymmetric 3D matrix fluid, Modin–Preston) | **Hand proof** (`note.tex`: `prop:axi`); block and real-form identities **Machine-checked** | `lean/core/NineFourths.lean`: `swirl_block_two`, `swirl_block_three`, `swirl_entrywise`, `phase_comm_block`, `phase_decode`. Rust: `rust/src/axisymmetric.rs`. |
| `thm:3dsym` (Symmetric 3D matrix flows: (a) flat $T^3$ translation-invariant; (b) free isometric $S^1$ actions over $S^2$) | Block identity, real-form recovery, and 4-product upper bound **Machine-checked** for every size; fluid reduction, trajectory convergence of (a), and smooth-state consistency of (b) are **Hand proofs** (refereed automatically); trajectory convergence for (b) is **Open** | `lean/core/ThreeD.lean`: `block_comm_restrict_II`, `canon_block_comm_II`, `realForm_parts_and_recovery`, `realForm_embeddings_skew`, `realForm_comm_recovers_product`, `canon_realForm_comm_recovers_product`, `field25D_four_products`, `field25DHopf_four_products`, `field25DG_four_products`. `lean/mathlib/Whole/BlockMul.lean`: `block_commutator`, `recover_twice`, `physicalP_skew`, `physicalZ_skew`, `physical_block`, `physical_recovery`, `field_four_products`. Rust: `rust/src/threed.rs`. Hand proofs: the author's private derivation notes (§1). |
| `thm:3dunique` (No point-by-point law in 3D; uniqueness of Lie bracket $[u,v]$ under $\mathrm{SDiff}_\mu^0$) | $\mathbb{R}^3$ pointwise vanishing, scalar contrast, full first-order $\mathrm{SL}(3,\mathbb{R})$ classification, orders $r \not\equiv 1 \pmod 3$ (including $r = 2, 3$), and $C^2$ bracket pullback **Machine-checked**; higher orders $r \ge 4$ ($r \equiv 1 \pmod 3$), divergence-free jet complement, and curved-manifold passage are **Hand proofs** (refereed automatically) | `lean/mathlib/Whole/NoPointwiseLaw.lean`: `bilinear_zero_of_weights`, `no_pointwise_law`, `scalar_product_relabelling`. `lean/mathlib/Whole/FirstOrderLaw.lean`: `first_order_classification`, `first_order_equivariant_iff`, `first_order_trace_free`, `first_order_antisymmetrization`. `lean/mathlib/Whole/HigherOrder.lean`: `no_higher_law_of_mod`, `no_second_order_law`, `no_third_order_law`, `no_higher_sl_law_of_mod`, `no_second_order_sl_law`, `no_third_order_sl_law`. `lean/mathlib/Whole/Bracket.lean`: `bracketLaw_apply`, `bracket_relabelling`, `bracket_constant`, `bracket_constant_matrix`. `lean/core/ThreeD.lean`: `sl3_index_balance`, `sl3_contraction_balance`, `sl3_two_pairings_dec`, `sl3_div_free_kills_second_pairing`. Hand proof: see the note (forthcoming in this repository) (§2). |
| `prop:record` (Equal-time 3D Navier–Stokes record match, $n_*(\mathrm{Re}) = \mathrm{Re}^{1+o(1)}$) | **Hand proof** (conditional on K41 and `thm:openai`); 3-torus curl construction verified in **Exact Rust** ($m = 1, 3$); conditional exponent assembly **Machine-checked** | Hand proof: see the note (forthcoming in this repository) (§1). Lean 4: `lean/core/Chain.lean` (`s6_conditional_whole_cost`, `s6_canonical_conclusion`); `lean/core/ThreeD.lean` (`threed_cell_and_cut_exponents`). Rust: `rust/src/whole.rs` (`exact_pass_t_torus_m1_and_m3`). |
| `prop:aniso` (Anisotropic box penalty $\omega(x,y,z) \ge \frac{3}{4}(x+y+z)$) | **Machine-checked** (conditional on OpenAI's rectangular formula `eq:rect`) | `lean/core/WholeAndCuts.lean`: `rectExcess_eq_zero_iff`, `rectExcess_reciprocal_form`, `rectExponent_ge_extremal`, `rectExponent_eq_extremal_iff`. `lean/core/NineFourths.lean`: `penalty_identity`, `penalty_nonneg`, `penalty_eq_zero_iff`, `active_gap`, `flat_gap`. Rust: `rust/src/whole.rs`, `rust/src/tripod.rs`. |
| `prop:viscsync` (Viscous synchronisation meets eddy turnover at $\eta$; tripod contact iff $h = 1/3$) | **Hand proof** for oscillator balance (conditional on K41 and eddy-as-oscillator model); K41 fraction algebra and tripod contact equivalence **Machine-checked** | `lean/core/Chain.lean`: `s5_constant_flux_h`, `s5_kolmogorov_exponents`, `s5_tripod_price_eq_contact`, `s5_contact_iff_kolmogorov`, `s5_tripod_contact_iff_kolmogorov`. Rust: `rust/src/chain.rs`. |
| `thm:test` (Finite separating test $S = M_1 \mathrm{adj}(M_0) M_2 - M_2 \mathrm{adj}(M_0) M_1$) | **Machine-checked**: $S = 0$ for every response $U\,\mathrm{diag}(d_i)\,V$ and for their limits; $S \neq 0$ for $2\times 2$ matrix multiplication | `lean/mathlib/Whole/SeparatingTest.lean`: `separatingTest_simultaneous_diagonal`, `separatingTest_limit_real`, `separatingTest_witness_eq`, `separatingTest_witness_ne_zero`, `witness_not_limit_of_simultaneous_diagonal`. Background: Strassen 1983; Landsberg–Michałek 2015. |
| Zero-excess spacetime record results (projected 3D bracket on $T^3$/$S^3$; Toeplitz lag kernel; group-convolution overshoot $39/16$) | **Hand proofs** (refereed automatically); 3D cell/cut and $39/16$ overshoot exponent arithmetic **Machine-checked** | Hand proofs: the author's private derivation notes (§3), the author's private derivation notes (§4). `lean/core/ThreeD.lean`: `threed_cell_and_cut_exponents`, `threed_group_conv_fails_at_nine_fourths`, `threed_group_conv_gap_general`. Rust: `rust/src/threed.rs`. |
| `hyp:3dwhole`, `hyp:pacemaker`, `hyp:bio-scaling`, `tab:proxies`, and Section 5 premise steps (1, 3, 4, 5) | **Premise / Hypothesis** | Open physical and biological claims stated for empirical falsification (`whole.tex`, Section 8). |
| `read:metatime`, `read:viscosity`, `read:local-re`, `read:blowup-time`, `read:codes`, `read:3d` | **Reading** | Author's physical and ontological interpretations (`whole.tex`). |

**Two items not machine-checkable with today's library, and why.**
1. *Passage from local $\mathrm{SL}(3,\mathbb{R})$ jet classifications on $\mathbb{R}^3$ to a diffeomorphism-equivariant bidifferential operator on a connected closed curved volume three-manifold* (`thm:3dunique`). Completing this passage formally requires volume-preserving (Darboux/Moser) local coordinates, extension of local volume-preserving diffeomorphism germs to global elements of $\mathrm{SDiff}_\mu^0$, a volume-preserving flow-box theorem straightening any nonvanishing divergence-free field, and continuity across its zero set; current Mathlib lacks that differential-geometric infrastructure.
2. *Trajectory convergence of the structure-preserving matrix fluid models* (`thm:3dsym`(a), and open even by hand for `thm:3dsym`(b)). Formalising the finite-interval $C([0,T], L^2 \oplus L^2)$ convergence proof for translation-invariant 3D Euler on $T^3$ (or smooth-state spherical-harmonic quantization convergence on circle bundles over $S^2$) requires Sobolev/Fourier-tail estimates, quantization commutators, and PDE Grönwall bounds for Euler flows that are not yet available in Mathlib.

**Where.**
- the companion paper: Section 1 (`sec:intro`), Section 8 (`sec:limits`, item 6).
- Verification reports: `lean/mathlib/REPORT.md`, `lean/core/CLOCK_THEOREM_REPORT.md`, `lean/core/WHOLE_AND_CUTS_REPORT.md`, `lean/core/EXPLAINED.md`.
- Audit scripts: `lean/core/verify.sh` (172 audited theorems), `lean/mathlib/verify.sh` and `lean/mathlib/Audit.lean` (69 audited theorems), `rust/Cargo.toml` (64 exact-arithmetic unit tests).

---

### 13. The heart has a central clock (the pacemaker), contradicting the claim that healthy living tissue lacks a central clock.

**Answer.** Calling the healthy heart centrally clocked inverts the physiological evidence. In a healthy heart, the beat-to-beat interval varies continually across timescales; it is the loss of that variability—rigid, metronomic, clock-like timing—that marks pathology and is associated with increased mortality after myocardial infarction (Kleiger et al. 1987; Task Force 1996), paralleling the loss of physiological complexity seen in ageing (Lipsitz and Goldberger 1992). The paper uses the heart only as one example of variable timing within a tissue (`hyp:pacemaker`) and as a candidate venue to look for the parameter-free scaling exponent (`hyp:bio-scaling`): the appropriate contraction strength for each portion of the cardiac wall depends on the state of the whole heart, so the beat is a computation over the whole. Because the thesis contrasts variable timing against rigid clocking within a tissue, healthy heart-rate variability supports it rather than contradicting it.

**Where.**
- the companion paper: `hyp:pacemaker`, `hyp:bio-scaling` (Section 6, `sec:life`), Section 8 (`sec:limits`, item 1).
- Sources: Kleiger, Miller, Bigger and Moss (1987, DOI:10.1016/0002-9149(87)90795-8); Task Force of the European Society of Cardiology and the North American Society of Pacing and Electrophysiology (1996, DOI:10.1161/01.CIR.93.5.1043); Lipsitz and Goldberger (1992, DOI:10.1001/jama.1992.03480130122036).

---

### 14. The non-flat three-part phase example uses reciprocal rational ratios ($2$ and $1/2$) in Lean, whereas the paper uses unit phases ($-1$ and $-1$).

**Answer.** Both are exact instances of the same algebraic equivalence—a nowhere-zero pairwise array admits a common clock $X_{ij} = u_i u_j^{-1}$ if and only if every directed triangle closes ($X_{ij} X_{jk} X_{ki} = 1$)—using different base conventions. In `whole.tex` (Section 3, `sec:clocks`), the paper works with unit complex phases ($H_{ji} = \overline{H_{ij}}$) and takes every entry of the $3\times 3$ array equal to $1$ except $X_{02} = X_{20} = -1$, giving triangle holonomy $-1 \neq 1$ and full triangle sum $\mathrm{tr}(X^3) = 15$ against $27$ for the flat table of ones. In pure core Lean 4 (`lean/core/Chain.lean`), where the formalisation stays over $\mathbb{Q}$ without complex numbers, `nonFlatExample3` sets $X_{02} = 2$ and $X_{20} = 1/2$ with all other entries $1$, preserving $X_{ji} = X_{ij}^{-1}$ and $X_{ii} = 1$. Theorem `s4_nonflat_example_n3` proves that the $(0,1,2)$ triangle product is $1/2 \neq 1$, that no common clock exists, and that the triangle sum equals $57/2$ against $27$ for every flat array. The unit-phase table with $X_{02} = X_{20} = -1$ satisfies the same hypotheses over $\mathbb{Q}$ as well, so the general theorem `s4_common_clock_iff_triangles_close` covers both conventions identically.

**Where.**
- the companion paper: Section 3 (`sec:clocks`, "Excess belongs to the law, separate from single-state common clocks").
- `lean/core/EXPLAINED.md`: Step 5 ("When does a common clock exist?").
- Lean 4: `lean/core/Chain.lean` (`HasCommonClock`, `TrianglesClose`, `nonFlatExample3`, `s4_common_clock_iff_triangles_close`, `s4_triangle_product_one_iff_triangles_close`, `s4_nonflat_example_n3`).
- Rust: `rust/src/chain.rs` (`s4_flat_iff_triangles_close_and_factorisation`, `s4_nonflat_counterexample_breaks_factorisation`).

---

### 15. Zeitlin's matrix fluid is a classical ODE on su(N) with an N^2-number state at each instant and global existence, yet its law has excess 1/4; so excess in a law does not exclude a classical state. (Also: the cross product has rank 5 over cut 3.)

**Answer.** Writing the Zeitlin model as an ODE in one time variable t assumes a central clock: every entry of W(t) is updated against the same t. That is the clocked description, and on a clocked machine it exists, which the thesis grants. The thesis concerns a system with no central clock, where no single t indexes a complete state; the N^2-number state at an instant is then exactly what cannot be registered. The excess is an asymptotic exponent; a fixed-size gap such as rank 5 against 3 for the cross product has no exponent and carries no excess.

**Where.** paper Section 5 (five-step argument, steps 3 to 5); Theorem thm:zeitlin; definition of excess (Section 2).

---

**Machine-checked** (`lean/mathlib/Whole/Objections.lean`, Rust `rust/src/objections.rs`): `clockEquiv_iff_triangles` proves that, with no common clock, two pair tables are the same record exactly when their triangles through one part agree; `clockEquiv_entry_not_invariant` proves every off-diagonal entry can be changed by a clock shift. The N^2-number instantaneous state exists only once n - 1 clock origins are fixed, which is what a central clock supplies.

### 16. K41 gives Re^(9/4) only for second-order (Laplacian) damping in three dimensions; with damping (-Delta)^alpha the cell count is Re^(9/(6 alpha - 2)), and in 2D it is different, while omega = 9/4 depends on neither.

**Answer.** Correct arithmetic, and it is the thesis's point: the match selects three dimensions and diffusive synchronisation. Molecular viscosity is diffusion of momentum, a Laplacian; hyperviscosity is a numerical device and Ekman drag is friction imposed from outside. The paper's Section 7 treats dimension as the variable (2D blows up, 4D is unstable, 3D is the solution). In tissue the synchronising term of the cable equation is also a Laplacian. The prediction r ~ c^(9/8) uses only omega and does not depend on the damping law.

**Where.** paper Section 7; Hypothesis hyp:bio-scaling; eq:k41.

---

**Machine-checked** (`Whole/Objections.lean`): `cellExp_diffusive_iff` proves that with ordinary (diffusive) viscosity the cell exponent equals 9/4 if and only if the dimension is 3; `cellExp_threeD_iff` proves that in three dimensions it equals 9/4 if and only if the damping is ordinary viscosity; `cellExp_counterexamples` gives 9/10 for fourth-order damping and 3/2 in two dimensions. The match selects three dimensions and diffusive synchronisation.

### 17. Physiological salt screens static electrostatics at a Debye length under 1 nm, so residues do not all interact electrostatically.

**Answer.** Corrected in the paper: residues interact across the low-dielectric interior and on times shorter than the counter-ion cloud needs to screen them. The paper already treats uniform screening as a synchroniser (a clock); the counter-ion relaxation time is the clock in the sense of the thesis.

**Where.** paper Section 6 (bioelectricity paragraph on proteins).

---

### 18. The clock gauge X_ij -> e^{i(s_i - s_j)} X_ij needs oscillating parts; quasi-static resting potentials shift by one shared constant, and ohmic drive G_ij (V_i - V_j) factors like the counterexample.

**Answer.** The gauge acts on the timing of events (channel openings, calcium transients, oscillations), not on DC levels; a static voltage pattern is a record. Ohmic drive with fixed conductances is indeed the factorising case and carries no whole; the relational content sits in voltage-gated, history-dependent conductances on pairs, which do not factor into single-cell values.

**Where.** Theorem thm:clock hypotheses; counterexamples (Proposition on clock counterexamples); paper Section 6.

---

**Machine-checked** (`Whole/Objections.lean`): `ohmic_triangle_sum_zero` proves that if every junction responds only to the difference of its two endpoint readings, the closed-triangle sum is identically zero (`ohmic_triangle_factor` gives the eight single-part products that cancel). Such junctions are the counterexample the paper already gives, not a gap in it.

### 19. Biological couplings are sigmoidal and higher-order, not trilinear.

**Answer.** Thresholds are the code-forming layer of the paper: the interior whole is bound to a boundary that writes discrete records. Higher cyclic laws tr(X_1 ... X_k) reduce to chained matrix products and keep the exponent.

**Where.** paper Section 6 (code-forming layer).

---

### 20. Measured response matrices are noisy; adj(M_0) amplifies noise; generic noisy tensors have full rank, so r ~ c^(9/8) needs an effective rank. The His-Purkinje system synchronises activation within a beat.

**Answer.** Measurement design is outside a theoretical paper; any test needs an effective rank fixed before fitting and a shuffled null. The paper's heart example concerns beat-to-beat variability and the dependence of each region's contraction on the whole chamber, not activation timing within one beat.

**Where.** Theorem thm:test; Hypothesis hyp:pacemaker.

---

### 21. An ordinary computer multiplying matrices passes the proposed test (its response has the multiplication tensor, a nonzero commutator and the excess), so the test cannot separate the whole from a classical system.

**Answer.** A computer is the clocked case: every operation is scheduled against one clock, and the thesis grants that a clocked machine computes the tensor classically. The test separates a response from every bank of independent channels; what makes the result bear on the thesis is that the system tested has no central clock. The physical claim is about such systems, where the separated products would have to be registered in measured time without a shared schedule (step 3 premise, step 4).

**Where.** paper Section 5, five-step argument; Theorem thm:test; Theorem thm:clock.

---

**Machine-checked** (`Whole/Objections.lean`): `clockEquiv_entry_not_invariant` proves that the entries a computer stores are not clock-invariant; storing them presupposes the clock the computer has.

### 22. Adding linear viscous damping to a matrix fluid leaves the quadratic interaction tensor, and so its excess, unchanged however strong the damping; so viscosity cannot remove the excess.

**Answer.** Correct for the law, and the paper does not say viscosity changes the exponent of the law. Viscosity acts as a clock on the scales it locks: by Proposition prop:viscsync, viscous phase locking sets in at the Kolmogorov scale, so it fixes the side of the whole that can carry the relational content (side of order Re, which falls as viscosity rises). The excess stays 1/4; the whole it belongs to shrinks. That is the sense of "viscosity erodes the dynamic complexity" and of Re as dynamic complexity divided by synchronisation.

**Where.** paper prop:viscsync, eq:k41, prop:record; thesis statement in Section 1.

---

**Machine-checked** (`Whole/Objections.lean`): `polarize_quadPlusLinear`, `symBilinearOfQuad_indep_linear` and `symTensor_indep_linear` prove that adding any linear damping leaves the interaction tensor, and every invariant of it, unchanged. Viscosity therefore acts by setting the side of the whole (Proposition prop:viscsync), the role the paper gives it.

### 23. The number of products needed to evaluate a law is not the number of memory cells or simultaneous degrees of freedom; operations can be sequential with reused memory.

**Answer.** Sequential evaluation with reused memory needs relative timing to be registered: something must establish that one product is finished before its memory is reused. That can be a master oscillator or local handshakes, as in asynchronous circuits; a handshake is a local clock, paid for once per event between two parts. "No central clock" in the thesis means no such registration is paid for across the whole, not merely no master oscillator. Under that definition each separated product is a registered event, and the heat bound applies to a registrar that must reset bounded memory in steady state; reversible evaluation with unbounded memory evades it. The identification of products with registered events remains a premise (P; step 3 of the five-step argument), not derived. An earlier version of this answer said reuse requires a central clock; that was broader than the formal results.

**Where.** paper Section 5, step 3.

---

### 24. Lacking a master clock, not being synchronised, and obeying the phase symmetry of the Clock Theorem are three different conditions; pair relationships may also not vary independently.

**Answer.** The theorem's hypotheses are stated separately (H1 gauge symmetry, H2 triangle coefficient or vanishing self-terms, H3 independent variability), and the factorising counterexample shows what happens when H3 fails. The thesis identifies "no central clock" with H1: no registered absolute origin, only relative timing. Whether a given biological system meets H3 is part of Hypotheses 2 and 3.

**Where.** Theorem thm:clock; counterexamples in Section 3; hyp:pacemaker, hyp:bio-scaling.

---

### 25. Viscosity, screening, inhibition, pacing and clamping are different interventions; damping and phase locking should be separated.

**Answer.** In the thesis each counts as a synchroniser in so far as it imposes a common timing on parts; the paper names them together as examples of that role. Distinguishing their effects experimentally is a matter for empirical work.

**Where.** paper Section 6 (Reynolds-like number for tissue).

---

### 26. Rapid protein folding is already explained classically by a small energy bias (Zwanzig 1992).

**Answer.** The paper cites Zwanzig for exactly that analysis and gives its own account alongside it: the chain folds as one whole because its electrical interactions are unclocked within the screening time. The two are compatible; an energy bias describes the landscape, the thesis describes what kind of whole traverses it.

**Where.** paper Section 6 (proteins); Zwanzig 1992.

---

### 27. "Clock" slides between a coordinate choice, physical synchronisation and causal scheduling. A classical relational model (matrices modulo diagonal gauge, loop observables, gauge-equivariant dynamics) has every algebraic feature the argument uses. What classifies a system as clocked before the conclusion is known?

**Answer.** A computer is a low-dimensional logic machine. The clock in the thesis is not a time coordinate. It is what makes a machine low-dimensional: it holds each part's state to a tolerance and advances it at counted events. The causally effective state is then a finite set of registered distinctions, and the machine's logic operates on those alone. It produces an outcome by colliding low-dimensional pieces: products of registered entries, each written and read at a counted step. To evaluate a whole this way, it pays the separated-product count, $n^{9/4}$ products for $T_n$ against the $n^2$ of any cut. Any difference inside a tolerance is suppressed before it reaches the next step.

That definition classifies a system before any outcome is known. Perturb one part within its class. A clocked system restores the perturbation, so that it makes no difference downstream. An unclocked system carries it forward, so that its timing is causally significant at every grain. A local handshake in an asynchronous circuit is a clock under this definition: it holds each event to completion and counts it (Objection 23). A time coordinate is not a clock: writing $W(t)$ is a description and maintains no tolerance. The classical relational model, as written, is a mathematical object. Any machine that evaluates it holds entries to a tolerance at counted steps, which is the clocked case that the thesis grants (Objection 21). Whether a physical system is clocked is therefore an empirical question, settled in advance of the separating test: does the system maintain tolerances on its parts' relative timing?

What remains is a premise, not a theorem: that a physical system maintaining no such tolerance is not faithfully described by a low-dimensional logic of registered entries. This premise is the thesis's own (P, step 3). The answer above locates the premise; it does not derive it. An earlier answer to Objection 15 said that writing $W(t)$ assumes a central clock. A time coordinate is notation; the classification rests on maintained tolerances.

**Where.** Lean: `Metatime.lean` (a registered clock counts completed writes in integers at a bounded rate) and `SteadyRegistrar.lean` (with bounded memory, it must pay for resets). Paper: Section 3 (`sec:clocks`) and Section 5, step 3.

#### Premise P, decomposed

- **P1 (definition).** Registered time is the count of completed writes.
- **P2 (scope).** The original premise is false for computation in general. Reversible computation need not dissipate heat for erasure. An injective carry-forward step preserves input distinctions, including a deviation that crosses a tolerance boundary, so it cannot merge those inputs into a single stable record state by restoration. [Bennett (1982), *International Journal of Theoretical Physics* 21:905–940](https://doi.org/10.1007/BF02084158).
- **P3 (theorem).** With one nontrivial restoring write after each of $r$ separated products, registered time advances by $r$ and the restoration heat is at least $r k_B T_{\rm env}\ln 2$. For a largest occurring tolerance class with $k$ equally likely states, a restoring write erases $\log_2 k$ bits. The uniform ensemble is explicit in the heat model. Existing rank lower bounds therefore give heat lower bounds for machines satisfying `RestoresAfterEachProduct`. [`Unification/Restoring.lean`](lean/mathlib/Unification/Restoring.lean).

---
