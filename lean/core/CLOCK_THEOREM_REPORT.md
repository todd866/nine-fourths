# Clock Theorem — Verification Report

Verification summary for `lean/core/ClockTheorem.lean` (pure Lean 4 core stdlib, no Mathlib, no `sorry`/`admit`, no user-declared axioms, no `native_decide`; 27 theorems audited under `#print axioms`) and `rust/src/clocks.rs` (zero-dependency Rust, exact `i64`/`i128` and `Rat` arithmetic).

## Item-by-Item Status Table

| Item | Description | Status | Lean Theorems (`ClockTheorem.lean`) | Rust Exact Checks (`clocks.rs`) | Scope & Honest Notes |
|---|---|---|---|---|---|
| **A** | Gauge criterion: `X_{i1 j1} Y_{i2 j2} Z_{i3 j3}` is invariant under every clock shift `X_{ij} -> phase(s_i - s_j) X_{ij}` iff its integer weight vector `outDeg - inDeg` vanishes; on off-diagonal arrays (`i_r != j_r`), the only balanced monomials are the two distinct-triangle orientations `X_{ij} Y_{jk} Z_{ki}` and `X_{ij} Z_{jk} Y_{ki}` | **PROVED IN LEAN general** & **EXACT RUST TEST** | `phaseShift_eq_dot_weight`, `gauge_invariant_iff_weight_zero`, `isBalanced_iff_outDeg_eq_inDeg`, `offDiag_balanced_iff_triangles`, `triangle_orientations_disjoint`, `balanced_iff_classes` | `check_gauge_and_counts`, `exact_gauge_criterion_counts_and_16_orbits` | Proved in Lean for arbitrary `n : Nat`. Torus phase invariance is modeled additively on the exact character lattice `s : Fin n -> Int` (`phaseShift m s = sum_v weightVec m v * s v`). Equal weights `(1, 1, 1)` across the three legs are built into `phaseShift`; Rust additionally verifies the referee's negative control that unequal weights `(1, 1, -2)` leave `X_{ij} Y_{ij} Z_{ij}` invariant off the diagonal. Exhaustively checked over all `n^6` monomials for `n = 3..=6` in Rust. |
| **B** | Counts: exact number of invariant monomials on full arrays equals `n^3 + 3 n^2 (n - 1) + 2 n (n - 1) (n - 2)` (and `2 n (n - 1) (n - 2)` off-diagonal); exact number of `S_n`-orbits under simultaneous relabelling is `16 = 5 + 9 + 2` for `n >= 3` | **PROVED IN LEAN general** & **EXACT RUST TEST** | `isBalancedBool_eq_true_iff`, `countBalanced_formula`, `countOffDiagBalanced_formula`, `classifyOrbit_isSome_iff_balanced`, `classifyOrbit_perm_invariant`, `orbitRep_classify`, `orbits_eq_sixteen` | `check_gauge_and_counts`, `exact_gauge_criterion_counts_and_16_orbits` | Lean proves both exact summation formulas over `(Fin n)^6` for all `n : Nat` (using `Nat` truncated subtraction, valid at `n = 0, 1, 2` as well) and the complete 16-orbit bijection (`Orbit16`) for all `n >= 3`. Rust exhaustively enumerates `n = 3..=6` (`93, 256, 545, 996` total; `12, 48, 120, 240` off-diagonal; `[5, 9, 2]` orbits) and cross-checks against brute-force `S_n` permutation action for `n = 3, 4`. |
| **C** | Block restriction: for disjoint `m`-element sets `I, J, K` inside `n >= 3m`, restricting `X` to `I x J`, `Y` to `J x K`, `Z` to `K x I` turns `Delta_+` into the `m x m` matrix multiplication trilinear form `sum_{a,b,c} A_{ab} B_{bc} C_{ca}`, kills `Delta_-`, and kills every loop and two-cycle invariant; swapping `Y` and `Z` blocks isolates `Delta_-` | **PROVED IN LEAN general** & **EXACT RUST TEST** | `block_restriction_trianglePlus`, `block_restriction_triangleMinus_zero`, `block_restriction_non_trianglePlus_zero`, `block_restriction_swapped_isolates_triangleMinus` | `check_block_restriction`, `exact_block_restriction_isolates_matmul` | Lean proves all four structural theorems for general `m, n : Nat` with `3 * m <= n` on the canonical disjoint blocks `[0, m), [m, 2m), [2m, 3m)` (any other disjoint `m`-element sets are `S_n`-conjugate). Rust checks 42 exact rational trials across `n = 3..=9` (`m = 1, 2, 3`) on both contiguous and interleaved (`3t, 3t+1, 3t+2`) blocks, verifying all 16 orbit sums and arbitrary 16-orbit linear combinations in both forward and swapped placements. |
| **D1** | Counterexample 1: `M` cells with `q` local ticks under independent cyclic shifts `(Z/q)^M` and cell permutations `S_M` leave `sum_{i,a} u_{ia} v_{ia} w_{ia}` invariant, and the observable equals the diagonal tensor `D_{Mq}` | **PROVED IN LEAN general** & **EXACT RUST TEST** | `finSumZ_perm`, `counterexample1_invariant`, `counterexample1_is_diagonal_tensor` | `check_counterexample1`, `exact_counterexample1_cyclic_cells_diagonal` | Lean proves invariance under every `(pi, s) in S_M x (Z/q)^M` and exact equality with `diagForm (M * q)` for all `M : Nat` and `q > 0`. Rust exhaustively tests all `q^M * M!` group elements for `(M, q) in {(2,2), (2,3), (3,2), (3,3)}` and verifies via exact Gaussian elimination over `Rat` that all three flattening ranks equal `Mq` and every basis slice has rank `1`. |
| **D2** | Counterexample 2: rank-1 arrays `X_{ij} = u_i ubar_j`, `Y_{jk} = v_j vbar_k`, `Z_{ki} = w_k wbar_i` satisfy `sum_{i,j,k} X_{ij} Y_{jk} Z_{ki} = (ubar . v)(vbar . w)(wbar . u)` | **PROVED IN LEAN general** & **EXACT RUST TEST** | `counterexample2_rank_one_factorises`, `counterexample2_rank_one_factorises_rat` | `check_counterexample2`, `exact_counterexample2_rank_one_factorises` | Lean proves the factorisation identity for all `n : Nat` over both `Int` and `Rat`. Rust checks 20 rational trials across `n = 3..=6` and additionally verifies that the distinct-triangle sum `Delta_+` on rank-1 arrays reduces to the all-distinct loop tensor `D` evaluated on `(wbar * u, ubar * v, vbar * w)`. |
| **E** | All-distinct loop tensor: `4 D = (n - 2) s^{(x)3} - sum_i (s - 2 e_i)^{(x)3}` | **PROVED IN LEAN general** & **EXACT RUST TEST** | `distinctLoopD_coeff_identities`, `distinctLoopD_entrywise_identity` | `check_all_distinct_loop_tensor`, `exact_all_distinct_loop_tensor_identity` | Lean proves both the three arithmetic coefficient identities `(4, 0, 0)` in `n : Int` and the full entrywise identity for all `n : Nat` and all `i, j, k : Fin n`. Rust verifies all 432 entries across `n = 3..=6`, checks the trilinear evaluation on random rational vectors, and verifies via exact Gaussian elimination over `Rat` that all three flattening cut ranks equal `n`. Not formalized here: the ordinary tensor-rank lower bound `rk(D) > n` (the symmetric zero-diagonal slice argument). |
| **F** | Slot arithmetic as rational-exponent identities: `T_nu/T_L = R^1`, `T_L/tau_eta = R^(1/2)`, `T_nu/tau_eta = R^(3/2)`; cost exponents `(9/4) * {1, 1/2, 3/2} = {9/4, 9/8, 27/8}`; pairs exponent `2` vs cost `9/4` gives excess `1/4` | **PROVED IN LEAN general** & **EXACT RUST TEST** | `slot_ratio_composition`, `slot_cost_exponents`, `slot_pairs_excess` | `check_slot_arithmetic`, `exact_slot_arithmetic_identities` | Pure rational-exponent arithmetic over `Rat` (including K41 octave checks `(2/3)*(3/4) = 1/2`, `3*(3/4) = 9/4`, and parametric relative excess `(omega * e - 2 * e) / e = 1/4` for all `e != 0`). Explicitly conditional arithmetic only; no asymptotic limit or Navier–Stokes derivation is claimed. |

## Verification Commands and Output Tails

### 1. Lean formal verification (`lean/core/verify.sh`)

Command:
```bash
bash lean/core/verify.sh
```

Output tail:
```text
'ClockTheorem.block_restriction_non_trianglePlus_zero' depends on axioms: [propext, Quot.sound]
'ClockTheorem.block_restriction_swapped_isolates_triangleMinus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ClockTheorem.counterexample1_invariant' depends on axioms: [propext, Quot.sound]
'ClockTheorem.counterexample1_is_diagonal_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClockTheorem.counterexample2_rank_one_factorises' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClockTheorem.counterexample2_rank_one_factorises_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClockTheorem.distinctLoopD_coeff_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClockTheorem.distinctLoopD_entrywise_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClockTheorem.slot_ratio_composition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClockTheorem.slot_cost_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClockTheorem.slot_pairs_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
axiom audit: 186/186 theorems use only propext, Classical.choice, Quot.sound
OK: ontology formal layer verified cleanly
```

### 2. Rust unit tests (`cargo test`)

Command:
```bash
cargo test --manifest-path rust/Cargo.toml
```

Output tail:
```text
test clocks::tests::exact_slot_arithmetic_identities ... ok
test clocks::tests::exact_all_distinct_loop_tensor_identity ... ok
test clocks::tests::exact_counterexample1_cyclic_cells_diagonal ... ok
test clocks::tests::exact_counterexample2_rank_one_factorises ... ok
test clocks::tests::exact_block_restriction_isolates_matmul ... ok
test clocks::tests::exact_gauge_criterion_counts_and_16_orbits ... ok
...
test whole::tests::exact_pass_t_torus_m1_and_m3 ... ok
test tripod::tests::exact_tripod_identities_grid_and_controls ... ok
test half_zeitlin::tests::ryser_matches_naive_permanent ... ok
test half_zeitlin::tests::factorisation_and_borchardt_small ... ok
test torus_k2::tests::exact_torus_lifts_and_products ... ok

test result: ok. 53 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 4.92s
```

### 3. Rust full verification binary (`cargo run --release`)

Command:
```bash
cargo run --release --manifest-path rust/Cargo.toml
```

Output tail:
```text
=== (w) Clock theorem: gauge criterion, 16 orbits, block restriction, counterexamples, loop D, slot arithmetic ===
clocks  A/B n=3: 93 balanced monomials (12 off-diag triangles); 16 orbits [5, 9, 2]
clocks  A/B n=4: 256 balanced monomials (48 off-diag triangles); 16 orbits [5, 9, 2]
clocks  A/B n=5: 545 balanced monomials (120 off-diag triangles); 16 orbits [5, 9, 2]
clocks  A/B n=6: 996 balanced monomials (240 off-diag triangles); 16 orbits [5, 9, 2]
clocks  C: 42 disjoint-block trials (n=3..9, contiguous & interleaved): Delta_+ = tr(ABC), Delta_- = 0, all 14 loop/2-cycle orbits = 0
clocks  D: CE1 (4 (M,q) configs) invariant under (Z/q)^M x S_M and equal to D_{Mq}; CE2 (20 trials, n=3..6) rank-1 tr(XYZ) factorises
clocks  E: 432 entries checked for 4D = (n-2) s^3 - sum_i (s-2e_i)^3 (n=3..6); cut ranks [(3, [3, 3, 3]), (4, [4, 4, 4]), (5, [5, 5, 5]), (6, [6, 6, 6])]
clocks  F: rational-exponent slot arithmetic (9/4)*{1, 1/2, 3/2} = {9/4, 9/8, 27/8}, excess 9/4 - 2 = 1/4
ALL CHECKS PASSED
```
