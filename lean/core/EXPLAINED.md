# A whole and its record: the argument step by step

A system can be a whole: its parts are related in ways that no part-by-part inspection shows. Writing such a whole down as a **record** — a list of separate elementary events — takes more events than the parts alone can account for. For the simplest mathematical whole, square table multiplication, the exact exponent of that extra cost is now known to be nine-fourths. We take that nine-fourths result as an established external input and credit it to OpenAI.

In 1941, Kolmogorov counted the spatial cells needed to describe a three-dimensional turbulent flow. His count depends on the **Reynolds number**, a dimensionless measure of how strongly the flow pushes itself forward compared with how strongly internal friction smooths it out. Kolmogorov's count grows as the Reynolds number raised to the nine-fourths power. The argument here is that a turbulent flow is the record of a whole whose size is the Reynolds number.

Eight steps carry this argument from small tables to three-dimensional turbulent flow and separate what is proved from what is assumed. A computer proof checker and exact arithmetic verify the mathematics: why identical cuts hide different wholes, why part-sized channels cannot build a whole, why recording a whole costs more than its cuts, why removing individual clocks leaves table multiplication as the only three-way law with extra cost, when a common clock exists, how Kolmogorov's fractions follow from constant energy flow, how large a whole a Kolmogorov grid can hold, and what holds in three dimensions (proved for 3D flows uniform along one direction with all three velocity components, hand-proved and refereed for 3D bracket uniqueness, and zero equal-time excess for unrestricted 3D cells). One central link remains a premise rather than a theorem from the fluid equations: that real unrestricted 3D turbulence selects a whole whose size equals its Reynolds number.

## 1. Same parts, different wholes

**The claim.** Two three-way rules can look identical across every cut and still be different wholes. A **cut** splits a three-way rule (two inputs, one output) into one side against the other two, and its size counts the independent signals crossing that split. A **slice** freezes one input to a fixed table and looks at the response table between the other two sides. **Table multiplication** combines each row of one square table with each column of a second to make an output table.

**A small example.** Compare two rules that take two 4-number inputs and produce 4 outputs:

- Four separate channels multiply slot by slot. Setting the first input to 1 in slot one and 0 elsewhere leaves one active link between the second input and output (rank 1, isolating one part).
- 2-by-2 table multiplication pairs rows of the first table with columns of the second. Setting the first input to 1 in the top-left corner and 0 elsewhere still couples two entries of the second table to two outputs (rank 2). No nonzero first table gives a rank-1 slice.

| Rule | Cut size (all three sides) | Smallest nonzero slice |
|---|---|---|
| Four separate channels | 4 | Rank 1 (one isolated part) |
| 2-by-2 table multiplication | 4 | Rank 2 (pairs stay coupled) |

**What is checked.** Proved for 2-by-2 tables in Lean, with the slice bound proved for every size, and checked by computer for sizes 2 and 3.

**Status.** Proved for small cases. Cut-versus-slice separation is proved for 2-by-2 tables (slice bound for all sizes); applying it to a fluid is a premise.

## 2. Nothing built from the parts alone reproduces the whole

**The claim.** Because a whole couples pairs across every cut, nothing built from cut-sized independent channels can reproduce it — even if inputs are mixed with weighted sums before multiplying and outputs afterward.

**A small example.** Each cut of 2-by-2 table multiplication has size 4, and four separate channels use 4 multiplications. Suppose 4 separate multiplications could reproduce 2-by-2 table multiplication:

- The first input has 4 free numbers, while only 3 other multiplications (2, 3, and 4) must be silenced.
- With 4 unknowns and 3 linear equations, a nonzero first input always exists that turns off multiplications 2, 3, and 4, leaving only multiplication 1 active.
- That forces a rank-1 slice — impossible by Step 1 — so strictly more than 4 multiplications are needed.

**What is checked.** Proved for 2-by-2 tables over all rational weights by the Lean proof checker and confirmed by exact arithmetic in Rust.

**Status.** Proved for small cases. The impossibility of 4 channels for 2-by-2 tables is proved in Lean; the large-table gap between n\^2 and n\^(9/4) comes from OpenAI's result in Step 3.

## 3. Recording a whole takes more events than its parts account for

**The claim.** Recording an n-by-n table multiplication as separate single-number multiplications takes strictly more than the n\^2 entries per cut and fewer than the textbook n\^3 products. Under OpenAI's result, the minimum event count grows as n\^(9/4), an **excess** exponent of 1/4 above the cuts.

**A small example.** A 2-by-2 table has 4 entries per cut; the naive method uses 8 products, while Strassen's method uses 7. Multiplying top row 1, 2 and bottom row 3, 4 by top row 5, 6 and bottom row 7, 8:

- The 7 Strassen products are 65, 35, -2, 8, 24, 22, and -30, which combine to top row 19, 22 and bottom row 43, 50 — the exact product table.
- Repeating the 2-by-2 split keeps the event count strictly between the cut size and the naive count, while in exponents OpenAI's 9/4 (2.25) sits between 2 and 3 with excess 1/4:

| Table side | Cut size (side squared) | Strassen / Naive events |
|---|---|---|
| 2 | 4 | 7 / 8 |
| 4 | 16 | 49 / 64 |
| 8 | 64 | 343 / 512 |

**What is checked.** Proved for all 2-by-2 integer tables, all recursion depths, and the exact fraction order by the Lean proof checker, and verified by exact integer tests in Rust.

**Status.** Proved. The 7-event and 8-event identities, recursion counts, and fraction arithmetic are proved in Lean, while the large-size exponent 9/4 is taken as an established external input from OpenAI.

## 4. No clock of its own: why the surviving three-way relation is a table multiplication

**The claim.** When n parts carry content on ordered pairs, no part's own clock origin can be fixed, and parts can be relabelled freely, every surviving three-way law falls into one of 16 symmetry types; only the closed triangle on three distinct parts has any excess, and it contains table multiplication.

Two counterexamples show why each part of this setup is needed:

- Clocks inside the parts give no whole. If M cells each hold a local clock with q ticks, with unobservable cell labels and starting ticks, multiplying three signals slot by slot inside each cell is invariant yet costs its cut size (M times q), with zero excess.
- Pair relations that are nothing but differences of clock readings give no whole. If every pair entry is just the ratio of one part's clock reading to another's, even the closed-triangle sum splits into three separate one-part sums, leaving no table multiplication.

**A small example.** Shifting each part's clock shifts each pair by the difference of its two endpoints, so a three-way product survives if and only if each part sends out as many links as it receives. On distinct pairs, only the two directed triangles survive. Splitting n parts into three disjoint groups of size m kills every loop, two-way pair, and reverse triangle, isolating pure m-by-m table multiplication (at size 6, three groups of 2 give 2-by-2 multiplication). In the first counterexample, 2 cells with 3 ticks each give 6 channels with cut size 6 and cost 6.

| Number of parts | All balanced terms | Distinct-part triangles |
|---|---|---|
| 3 | 93 | 12 |
| 4 | 256 | 48 |
| 5 | 545 | 120 |
| 6 | 996 | 240 |

**What is checked.** Proved for every size in Lean (balance rule, counts, 16 types, block reduction, both counterexamples) and checked exhaustively for sizes 3 to 6, plus 42 block trials up to size 9.

**Status.** Proved. The classification of surviving laws, the reduction to table multiplication, and both counterexamples are proved for all sizes in Lean and checked exhaustively in Rust.

## 5. When does a common clock exist?

**The claim.** A table of nonzero pair ratios comes from a **common clock** — one reading per part whose ratios reproduce every pair — if and only if every triangle of three parts multiplies to 1 around the loop. When all three tables come from common clocks, their triangle sum splits into three separate one-part sums.

A plain caution applies: a common clock is not the same as no excess. Counterexamples go both ways: feeding freely varied common-clock tables into the closed-triangle rule can still recover table multiplication with excess 1/4, while scaling one non-closing table by one number at a time gives a rank-1 output with zero excess. The excess belongs to the three-way law on freely varied pair tables, not to whether one state admits a common clock.

**A small example.** Take three parts labelled 0, 1, and 2, with self-ratios 1 and reciprocal reverse ratios:

| Pair of parts | Forward ratio | Reverse ratio |
|---|---|---|
| 0 to 1 | 1 | 1 |
| 1 to 2 | 1 | 1 |
| 0 to 2 | 2 | 1/2 |

- Walking around 0 to 1 to 2 to 0 multiplies to 1 times 1 times 1/2 = 1/2, not 1, so no common clock fits.
- Adding all 27 three-part loops gives 57/2 (28.5), while any common-clock table paired with itself forces (1 + 1 + 1)\^3 = 27, missing the true sum by 3/2.

**What is checked.** Proved for every size over nonzero rationals in Lean and checked exactly in Rust for sizes 3 to 6.

**Status.** Proved. The common-clock equivalence, split-sum identity, and 3-part example are proved for all sizes in Lean; fluid pair probes are a premise.

## 6. Kolmogorov's count

**The claim.** Under Kolmogorov's 1941 scaling, a three-dimensional turbulent flow at Reynolds number Re needs Re\^(3/4) cells along each direction and Re\^(9/4) cells across the volume.

In a moving fluid, **viscosity** is the internal friction that smooths out sharp differences in speed, and an **eddy** is a swirling patch of fluid of a given size. The Reynolds number Re is the push of the large-scale motion divided by the smoothing of viscosity: fast, large, runny flows have a high Re, while slow, tiny, syrupy flows have a low one. Read the way this argument reads it, Re is the total dynamic complexity of the flow divided by the synchronising that measures it: viscosity acts as a central clock, and Re is how much of the motion escapes that clock. Energy cascades down from large eddies to small eddies at a steady rate. Smaller eddies turn faster, while viscosity smooths them out faster still; where viscosity's smoothing rate meets the eddy's turning rate sits the smallest surviving eddy. Constant energy flow fixes the speed-jump exponent at 1/3, giving Re\^(3/4) eddies per direction and Re\^(9/4) cells in volume.

**A small example.** Evaluate the Kolmogorov fractions at Re = 10,000 (10\^4):

| Quantity | Exact exponent | Value at Re = 10,000 |
|---|---|---|
| Speed jump across an eddy | 1/3 | — |
| Smallest eddies per direction | 3/4 | 1,000 |
| Cells in a 3D volume | 9/4 | 1,000,000,000 |

- Constant energy flow forces 3 times the speed-jump exponent to equal 1 (1/3); balancing smoothing and turning gives 1 / (1 + 1/3) = 3/4 per direction and 3 times 3/4 = 9/4 in volume.
- Assigning each direction's 3/4 cutoff to two equal arms of 3/8 hits exact balance (value 1) if and only if the speed-jump exponent is 1/3; trying 1/2 gives 2/3 per direction and misses balance at 8/9.

**What is checked.** Proved for all rational exponents in Lean and checked by exact rational arithmetic in Rust.

**Status.** Conditional. The fraction algebra and uniqueness of 1/3 are proved in Lean, conditional on Kolmogorov's scaling and constant energy flow.

## 7. The conclusion and its one premise

**The claim.** Recording a whole of size Re as separate events takes Re\^(9/4) events — matching Kolmogorov's cells — against cuts of size Re\^2. On the fluid side, a Kolmogorov grid at Re can carry a whole of side Re (up to sub-power corrections) and no larger.

Put as a calculation: working out what the flow does next is table multiplication on a whole of side Re, and that cannot be done in fewer than Re^(9/4) elementary multiplications. The one premise is that Re is the size of the whole selected by a turbulent flow, with freely varying pair relations read out by a physical measurement. What is proved on the fluid side is a capacity bound: at Kolmogorov's cutoff of Re\^(3/4) per direction, the resolved three-dimensional fluid interaction embeds roughly Re\^(9/4) independent product cells and can be evaluated from a constant multiple of Re\^(9/4) cells. With OpenAI's 9/4 exponent, a Kolmogorov grid at Re can carry a whole of side Re and no larger. The full equal-time interaction has zero excess because its own cuts are already Re\^(9/4); the excess belongs to the embedded whole, and proving dynamics selects it remains open.

**A small example.** At Re = 10,000, the exponents separate parts, cuts, and recorded events:

| Quantity | Exponent in Re | Scale at Re = 10,000 |
|---|---|---|
| Parts (size of the whole) | 1 | 10,000 |
| Pairs seen by one cut | 2 | 100,000,000 |
| Recorded events / Kolmogorov cells | 9/4 | 1,000,000,000 |

- The excess above a cut is a factor of Re\^(1/4), which is 10 at Re = 10,000 and grows with Re.
- Explicit three-dimensional periodic velocity fields at grid parameter 1 (8 wave modes) and parameter 3 (27 grid points, 1,000 wave modes) reproduce every independent cell product with zero residual.

**What is checked.** Conditional exponent assembly and consistency witness are proved in Lean; the 3D periodic fluid embedding is checked with zero residual in Rust.

**Status.** Conditional. The Re\^(9/4) deduction and Kolmogorov-grid capacity bound are proved; the premise that turbulence selects a size-Re whole is open.

## Step 8. Three-dimensional cases

**The claim.** Extending the argument to three dimensions separates cleanly into three results:

- **3D flow uniform along one direction with all three velocity components (proved).** Keep all three components of velocity while requiring the flow to be uniform along one direction (a periodic 3D box with translation symmetry; the same holds, at the level of single states, for flows with a circular symmetry over a sphere). One evaluation of its finite matrix model both reduces to four matrix products and embeds an arbitrary square table multiplication of half the matrix side — even on the real physical state space — giving the same excess above its cuts as table multiplication (exponent 9/4 against 2 under OpenAI's 9/4).
- **Unlabelled particles in full 3D (hand-proved and refereed, not machine-checked).** On a three-dimensional volume with unlabelled volume-preserving particles, the ordinary fluid Lie bracket is the only local bilinear differential law returning a velocity field, up to a single constant multiple.
- **Unrestricted 3D counted as cells at one instant (zero excess — what a record looks like).** With Re\^(3/4) cells along each of the three directions, unrestricted 3D flow has Re\^(9/4) cells in volume and equal-time cut size Re\^(9/4) as well, showing **no excess** above its cuts — which is what a record looks like, not an unrecorded whole. By contrast, trying to get turbulence from 3D group convolution multiplies Fourier blocks at cost K\^(ω + 1), which at K = Re\^(3/4) and ω = 9/4 gives exponent 3(9/4 + 1)/4 = 39/16, overshooting Kolmogorov's 9/4 by 3/16 and failing to match the turbulence exponent.

**A small example.** Take two 2-by-2 integer tables — A with rows (1, 2) and (3, 4), and B with rows (5, -1) and (2, 7) — whose product AB has rows (9, 13) and (23, 25) (not symmetric). Place A in a real skew-symmetric traceless 4-by-4 matrix P on disjoint blocks (I, J) and (1 + i) B in a skew-Hermitian 4-by-4 matrix Z on (J, I), with negative conjugate transposes in the opposite blocks:

- The top-left 2-by-2 block of [P, Z] is C = (1 + i) AB - (1 - i) (AB)\^T, whose real part is AB - (AB)\^T = (0, -10; 10, 0) and whose imaginary part is AB + (AB)\^T = (18, 36; 36, 50). Adding real and imaginary parts gives (18, 26; 46, 50) = 2 AB exactly, recovering the full table product from one physical evaluation; on the upper side, both the product-manifold field ([P, W], [P, Z]) and the Hopf field ([P, W + Z], [P, Z]) are linear combinations of just the four products PW, WP, PZ, and ZP.
- In the 3D uniqueness argument, balancing two vector inputs (a, b) against r copies of a derivative covector and one output test covector forces 2 = r + 1, so only first-order derivatives (r = 1) survive, with 2 index pairings; incompressibility kills the divergence pairing, leaving only the fluid bracket.
- Comparing the 3D exponents at ω = 9/4:

| 3D quantity or route | Exact exponent in Re | Relation to 9/4 |
|---|---|---|
| Cutoff per direction (K) | 3/4 | — |
| 3D cells / equal-time cut | 9/4 | Excess 0 (looks like a record) |
| Group convolution, 3(ω+1)/4 | 39/16 | Overshoots by 3/16 (fails) |

**What is checked.** Proved for all matrix sizes in Lean (`ThreeD.lean`): the disjoint-block commutator identity, Gaussian-integer real-form recovery (`Re C + Im C = 2 AB`), the four-product upper bound for both product-manifold and Hopf 2.5D fields, exact rational 3D exponent bookkeeping (including the 39/16 failure and 3/16 overshoot), and the index-balance arithmetic (`r = 1`) and finite pairing count (`2` pairings, `1` surviving divergence-free). Checked by exact integer, Gaussian-integer, and rational tests up to size 8 in Rust (`threed.rs`). The full 3D local bracket-uniqueness theorem is a hand proof checked by an independent referee and is NOT machine-checked; only its index-balance arithmetic step is checked in Lean.

**Status.** Proved for 3D flow uniform along one direction with all three velocity components (lower-bound embedding, real-form recovery, and four-product upper bound proved for all sizes; exponent 9/4 from OpenAI). In full 3D with unlabelled particles, uniqueness of the bracket is hand-proved and refereed, not machine-checked. Unrestricted 3D counted as cells at one instant is proved to show zero excess (what a record looks like), and the group-convolution route fails at 39/16.

## Summary

| Step | Claim in a few words | Status |
|:-----|:-------------------------------------------|:-------------------------|
| 1 | Identical cuts can hide different wholes | Proved for small cases |
| 2 | Cut-sized channels cannot build a whole | Proved for small cases |
| 3 | Recording a whole takes n\^(9/4) events | Proved (9/4 from OpenAI) |
| 4 | No own clocks leaves table multiplication | Proved |
| 5 | A common clock exists when triangles close | Proved |
| 6 | Kolmogorov's grid has Re\^(9/4) cells | Conditional |
| 7 | A size-Re whole matches Kolmogorov's grid | Conditional (one premise) |
| 8 | 2.5D proved; 3D bracket (hand); 3D cells no excess | Proved (2.5D) / Hand (3D) |

## How to run the checks

Run the Lean proof checker and axiom audit:

```bash
bash lean/core/verify.sh
```

Run the exact Rust arithmetic tests:

```bash
cargo test --manifest-path rust/Cargo.toml
```

## Where each step is checked

Lean: `lean/core/`. Rust: `rust/src/`.

- **Step 1.** `Chain.lean`: `s1_same_cut_ranks_T2_D4`, \
  `s1_different_wholes_slices`. `WholeAndCuts.lean`: \
  `T2_and_D4_equal_cut_ranks`, `T2_no_rank_one_slice_any_mode`, \
  `mulTensor_nonzero_slice_rank_ge_n`. `chain.rs`, `whole.rs`: \
  `s1_s2_cuts_vs_whole`, `exact_cuts_do_not_fix_whole`.
- **Step 2.** `Chain.lean`: `s2_D4_rank_le_four`, \
  `s2_T2_not_rank_le_four`, `s2_T2_not_restriction_of_D4`. \
  `WholeAndCuts.lean`: `T2_not_restriction_equiv_D4`, \
  `syllogism_lower_bound`. `chain.rs`, `whole.rs`: \
  `s1_s2_cuts_vs_whole`, `exact_cuts_do_not_fix_whole`.
- **Step 3.** `Chain.lean`: `s3_naive_length`, `s3_naive_reproduces`, \
  `s3_strassen_length`, `s3_strassen_reproduces`, \
  `s3_exponent_order`, `s3_side_powers`, `s3_recursion_counts_le`, \
  `s3_recursion_counts_strict`. \
  `chain.rs`: `s3_strassen_and_naive_records`.
- **Step 4.** `ClockTheorem.lean`: `gauge_invariant_iff_weight_zero`, \
  `offDiag_balanced_iff_triangles`, `countBalanced_formula`, \
  `countOffDiagBalanced_formula`, `orbits_eq_sixteen`, \
  `block_restriction_trianglePlus`, \
  `block_restriction_non_trianglePlus_zero`, \
  `counterexample1_invariant`, `counterexample1_is_diagonal_tensor`, \
  `counterexample2_rank_one_factorises_rat`. `clocks.rs`: \
  `exact_gauge_criterion_counts_and_16_orbits`, \
  `exact_block_restriction_isolates_matmul`, \
  `exact_counterexample1_cyclic_cells_diagonal`, \
  `exact_counterexample2_rank_one_factorises`.
- **Step 5.** `Chain.lean`: `s4_common_clock_iff_triangles_close`, \
  `s4_triangle_product_one_iff_triangles_close`, \
  `s4_triangleSum_factorises_outer`, `s4_nonflat_example_n3`, \
  `s4_triangleSum_factorises_clocks`. `chain.rs`: \
  `s4_flat_iff_triangles_close_and_factorisation`, \
  `s4_nonflat_counterexample_breaks_factorisation`.
- **Step 6.** `Chain.lean`: `s5_constant_flux_h`, \
  `s5_kolmogorov_exponents`, `s5_tripod_price_eq_contact`, \
  `s5_contact_iff_kolmogorov`, `s5_tripod_contact_iff_kolmogorov`. \
  `chain.rs`: `s5_viscosity_kolmogorov_and_tripod_contact`.
- **Step 7.** `Chain.lean`: `WholeHypotheses`, \
  `s6_conditional_whole_cost`, `s6_canonical_conclusion`. \
  `ClockTheorem.lean`: `slot_ratio_composition`, `slot_pairs_excess`, \
  `slot_cost_exponents`. `chain.rs`, `whole.rs`: \
  `s6_conditional_chain_assembly`, `exact_pass_t_torus_m1_and_m3`.
- **Step 8.** `ThreeD.lean`: `block_comm_restrict_II`, `canon_block_comm_II`, \
  `realForm_parts_and_recovery`, `realForm_embeddings_skew`, \
  `realForm_comm_recovers_product`, `canon_realForm_comm_recovers_product`, \
  `field25D_four_products`, `field25DHopf_four_products`, \
  `field25DG_four_products`, `threed_cell_and_cut_exponents`, \
  `threed_group_conv_fails_at_nine_fourths`, `threed_group_conv_gap_general`, \
  `sl3_index_balance`, `sl3_contraction_balance`, `sl3_two_pairings_dec`, \
  `sl3_div_free_kills_second_pairing`, `sl3_weight_count_dec`. \
  `threed.rs`: `threed_item1_block_commutator_sizes_up_to_8`, \
  `threed_item2_real_form_recovery_sizes_up_to_8`, \
  `threed_item3_upper_four_products_sizes_up_to_8`, \
  `threed_item4_exponents_and_failing_convolution_route`, \
  `threed_full_report_passes`.
