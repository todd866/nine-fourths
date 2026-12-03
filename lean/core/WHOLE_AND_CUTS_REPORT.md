# Whole Versus Its Cuts — Verification Report

Verification summary for `lean/core/WholeAndCuts.lean` (pure Lean 4 core stdlib, no Mathlib, no placeholders, no user-declared axioms, no `native_decide`) and `rust/src/whole.rs` (zero-dependency Rust, exact `Rat`, `Fp`, and cyclotomic `Q(i, sqrt(3))` arithmetic).

## Item-by-Item Status Table

| Item | Description | Status | Lean Theorems (`WholeAndCuts.lean`) | Rust Exact Checks (`whole.rs`) | Notes |
|---|---|---|---|---|---|
| **A1** | Tripod AM–HM bound `sum a_i - (sum 1/a_i)^(-1) >= (8/9) sum a_i` over positive rationals, equality iff `a1 = a2 = a3`, and `D(3/8, 3/8, 3/8) = 1` | **PROVED IN LEAN** & **EXACT RUST TEST** | `tripod_amhm_gap_identity`, `tripod_amhm_ge`, `tripod_amhm_eq_iff`, `tripod_price_three_eighths` | `check_tripod_arithmetic`, `exact_tripod_amhm_and_instances` | Proved directly over `Rat` (not only cleared integers); tested over 1,000 positive rational arm triples in Rust. |
| **A2** | Arms `3/8` give wires `3/4` and sum `9/4`; unit-arm tripod `D(1,1,1) = 3 - 1/3 = 8/3` and `6/(8/3) = 9/4` | **PROVED IN LEAN** & **EXACT RUST TEST** | `tripod_three_eighths_wires`, `tripod_unit_price`, `tripod_unit_ratio` | `check_tripod_arithmetic`, `exact_tripod_amhm_and_instances` | Exact rational arithmetic in both Lean and Rust. |
| **B1** | Rectangular excess `excess = 0 iff z <= xy/(x+y)`, `excess(1,1,1) = 1/4`, `excess(1,1,t) = (2t-1)^2/(4t)` for `1/2 <= t <= 1`, `excess(1,1,1/2) = 0` | **PROVED IN LEAN** & **EXACT RUST TEST** | `rectExcess_eq_zero_iff`, `rectExcess_cube`, `rectExcess_square_base`, `rectExcess_half_threshold` | `check_rectangular_law`, `exact_rectangular_law_and_extremal_comparison` | Proved over `Rat` for all positive `x, y, z`; tested on 1,311 sorted triples (including exact threshold points `z = xy/(x+y)`) and 11 points `t in [1/2, 1]`. |
| **B2** | Reciprocal identity `excess = (xyz/4)(1/x + 1/y - 1/z)^2` when `(x+y)z >= xy` | **PROVED IN LEAN** & **EXACT RUST TEST** | `rectExcess_reciprocal_form` | `check_rectangular_law`, `exact_rectangular_law_and_extremal_comparison` | Proved over `Rat` for all active positive triples; verified on all 554 active triples in the Rust grid. |
| **B3** | Comparison with extremal-price value: `x + y + excess(x,y,z) >= (3/4)(x+y+z)` with equality iff `x = y = z` | **PROVED IN LEAN** & **EXACT RUST TEST** | `rectExponent_ge_extremal`, `rectExponent_eq_extremal_iff` | `check_rectangular_law`, `exact_rectangular_law_and_extremal_comparison` | Holds unconditionally for all positive `x, y, z` (no failure regime): in the active regime the gap is `(x^2(y-z)^2 + y^2(z-x)^2 + z^2(x-y)^2)/(8xyz)`; in the flat regime `(x+y)(x+y-4z) = (x-y)^2 + 4(xy-(x+y)z) >= 0` implies `x+y >= 4z`, hence `x+y - (3/4)(x+y+z) = (x+y-3z)/4 >= z/4 > 0` strictly. Verified on 1,311 sorted triples (554 active, 757 flat). |
| **C** | Cuts do not fix the whole: `T_n` vs `D_{n^2}` have identical flattening ranks `n^2`, while slices and tensor rank separate them (`T_2` not restriction-equivalent to `D_4`) | **PROVED IN LEAN** & **EXACT RUST TEST** | `T2_flattenings_full_rank_dec`, `D4_flattenings_full_rank_dec`, `right_inv_rows_independent`, `T2_and_D4_equal_cut_ranks`, `rank_le_one_minor_zero`, `D4_has_rank_one_slices`, `mulTensor_nonzero_slice_rank_ge_n`, `T2_no_rank_one_slice1`, `T2_no_rank_one_slice_any_mode`, `homog_system_nontrivial`, `D4_rank_le_four`, `T2_not_rank_le_four`, `T2_not_restriction_equiv_D4` | `check_cuts_vs_whole`, `exact_cuts_do_not_fix_whole` | Lean: decidable right-inverse witnesses certify all three `4 x 16` flattenings of `T_2` and `D_4` have full row rank 4; `D_4` has rank-1 slices in every mode; every nonzero mode-1 slice of `T_n` has `n` independent rows (rank `>= n`); no nonzero slice of `T_2` in any mode is rank 1; and `rank(T_2) > 4`, ruling out both `T_2 <= D_4` and restriction equivalence. Rust: exact Gaussian elimination over both `Rat` and `Fp` (`p = 2^61 - 1`) confirms flattening ranks `[4,4,4]` for `T_2, D_4` and `[9,9,9]` for `T_3, D_9`, rank-1 basis slices for `D_{n^2}`, and rank `n * rank(A) >= n` on basis and random slices of `T_n`. |
| **D** | Commutator contains multiplication: 3x3 block matrices with `A` in block `(1,2)` and `B` in block `(2,3)` give `AB` in block `(1,3)` of `[A,B]`, and reversing isolates the other coefficient | **PROVED IN LEAN** & **EXACT RUST TEST** | `block_mul_12_23`, `block_mul_23_12_zero`, `block_comm_12_23`, `block_comm_reversed`, `block_bilinCombo_isolates_both`, `block_comm_size1`, `block_comm_size2` | `check_block_commutator`, `exact_commutator_contains_multiplication` | Lean: proved for arbitrary block size `m` over `Int` (including general `alpha XY + beta YX` isolating `alpha AB` and `beta AB` on reversal) plus explicit size-1 (`3 x 3`) and size-2 (`6 x 6`) theorems. Rust: exact tests across 60 random integer block trials covering block sizes `m = 1..6` (matrices up to `18 x 18`). |
| **E** | Pass T's 3-torus construction for `m = 1` and `m = 3`: exact `(curl N)_3(s) = a_s b_s` at all `m^3` grid points and Fourier support `|k|_inf <= 4m - 1` | **EXACT RUST TEST** (Rust only as specified) | N/A (Rust only) | `verify_pass_t_instance`, `check_pass_t_torus`, `exact_q12_cyclotomic_identities`, `exact_pass_t_torus_m1_and_m3` | Exact Fourier-space computation in `Q(i, sqrt(3)) = Q(zeta_12)`. Verified reality, mean-zero, and divergence-free conditions on `u, v`; exact grid-point residual `(curl N)_3(s) - a_s b_s = 0` at every site; exact Leray-projected Riesz pairing residual `-<w(c), P[N]> - sum_s a_s b_s c_s = 0`. Support of `N`: `m = 1` has max `|k| = [3, 1, 0]` (`|k|_inf = 3 <= 3`, 8 modes); `m = 3` (3 asymmetric integer/rational/mixed 27-point grids) has max `|k| = [11, 5, 2]` (`|k|_inf = 11 <= 11`, 1,000 modes). |
| **F** | Conditional syllogism (monotonicity under restriction): if a bilinear law contains `m x m` multiplication and every exact method for multiplication costs `>= L(m)`, every exact method for the law costs `>= L(m)` | **PROVED IN LEAN** | `contains_trans`, `syllogism_lower_bound`, `commLaw_contains_matMul`, `commLaw_lower_bound`, `rankDecomp_pullback_exact` | N/A (Lean only) | Pure conditional Lean structures (`BilinearLaw`, `Contains`, `ContainsMatMul`, `ExactCostModel`) with zero fluid-specific axioms, plus transitivity, concrete `ContainsMatMul` witness for `commLaw (3 * m)` from item D, and constructive proof (`rankDecomp_pullback_exact`) that bilinear rank decompositions satisfy restriction monotonicity. |

## Verification Commands and Output Tails

### 1. Lean formal verification (`lean/core/verify.sh`)

Command:
```bash
bash lean/core/verify.sh
```

Output tail:
```text
'WholeAndCuts.block_comm_12_23' depends on axioms: [propext, Classical.choice, Quot.sound]
'WholeAndCuts.block_comm_reversed' depends on axioms: [propext, Classical.choice, Quot.sound]
'WholeAndCuts.block_bilinCombo_isolates_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'WholeAndCuts.block_comm_size1' depends on axioms: [propext, Classical.choice, Quot.sound]
'WholeAndCuts.block_comm_size2' depends on axioms: [propext, Classical.choice, Quot.sound]
'WholeAndCuts.contains_trans' depends on axioms: [propext]
'WholeAndCuts.syllogism_lower_bound' depends on axioms: [propext]
'WholeAndCuts.commLaw_contains_matMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WholeAndCuts.commLaw_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WholeAndCuts.rankDecomp_pullback_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
axiom audit: 159/159 theorems use only propext, Classical.choice, Quot.sound
OK: ontology formal layer verified cleanly
```

### 2. Rust unit tests (`cargo test`)

Command:
```bash
cargo test --manifest-path rust/Cargo.toml
```

Output tail:
```text
test whole::tests::exact_tripod_amhm_and_instances ... ok
test whole::tests::exact_rectangular_law_and_extremal_comparison ... ok
test axisymmetric::tests::exact_axisymmetric_field_and_controls ... ok
test routing::tests::sharp_addresses_and_undersized_collisions ... ok
test half_zeitlin::tests::ryser_matches_naive_permanent ... ok
test whole::tests::exact_pass_t_torus_m1_and_m3 ... ok
test half_zeitlin::tests::factorisation_and_borchardt_small ... ok
test tripod::tests::exact_tripod_identities_grid_and_controls ... ok
test torus_k2::tests::exact_torus_lifts_and_products ... ok

test result: ok. 47 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.66s
```

### 3. Rust full check binary (`cargo run --release`)

Command:
```bash
cargo run --release --manifest-path rust/Cargo.toml
```

Output tail:
```text
half-b  sphere(e) total even N=4..50 (mod p=2^61-1=2305843009213693951): 24 sizes, 5200 first-order pairs, 96 full-rank eps checks, 48 random XY evaluations, 0 prime retries
=== (v) Whole versus its cuts: tripod, rectangular law, T_n vs D_{n^2}, block commutator, Pass T torus ===
whole   A: 1000 positive rational arm triples verified (AM-HM >= 8/9, eq iff equal; D(3/8)=1, D(1)=8/3, 6/(8/3)=9/4)
whole   B: 1311 sorted triples (554 active, 757 flat) verified (threshold, reciprocal form, >= (3/4)(x+y+z) eq iff cube)
whole   C: T_2/D_4 cuts [4, 4, 4]/[4, 4, 4] and T_3/D_9 cuts [9, 9, 9]/[9, 9, 9] (exact over Q and Fp); D has rank-1 slices, T_n has slice rank >= n
whole   D: 60 random integer block trials (sizes m=1..6): [U12(A),U23(B)]_(1,3) = AB, reversed = -AB, combo isolates both coeffs
whole   E: Pass T 3-torus exact in Q(i,sqrt(3)): m=1 support [3, 1, 0] (8 modes), m=3 (3 grids) support [11, 5, 2] (1000 modes), curl & Leray residual = 0
ALL CHECKS PASSED
```
