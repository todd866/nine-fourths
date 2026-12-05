# PulseBridge for grh-lean `72fead1`

The bridge identifies the determinant comparison used in the proof and proves the primon-gas identities for the same Mathlib zeta function. The project pin is Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Theorems

Names below are relative to `PulseBridge`. The root module is `PulseBridge`.

| Declaration | Statement |
| --- | --- |
| `Pulse.evolved`, `Pulse.record` | A pulse consists of an injective lift, an evolution, and a collapse. The record applies the collapse after the lift and evolution. |
| `Pulse.direct_collapse_merges`, `Pulse.collapse_forces_collision` | A map into a smaller finite record type identifies two inputs. For a pulse, if the record type is smaller than the evolved image, there are two distinct inputs with distinct evolved states and the same record. |
| `GrainSqueeze.floor_le_cap`, `GrainSqueeze.contradiction` | A quantity between a floor and a cap forces the floor to be at most the cap. A cap strictly below the floor gives a contradiction. |
| `gramPulse_record`, `conjugateGram_refl` | For a fixed twist, lift every tuple member by `L.lift ξ`, use identity evolution, and collapse to the complex Gram determinant. At the identity automorphism, the conjugate readout agrees with this record for the trivial twist. |
| `logCovolume_eq_record` | The size is the log of the supremum of the magnitudes in the conjugate Gram pulse record. |
| `covolumeLe_iff_logCovolume_le` | For an independent tuple, an injective untwisted lift, and any existing uniform cap, the upstream covolume predicate is equivalent to an upper bound on the log of the supremum of the determinant magnitudes. |
| `rh_cap_is_hadamard` | If each squared length at each conjugate is at most $e^h$, the upstream covolume predicate holds with cap $nh$, and that is also a cap for the log-size of the record. |
| `productFormula_zero_sum` | The real log absolute value of a rational and the logs of its $p$-adic absolute values sum to zero for a cutoff exceeding its absolute numerator and denominator. |
| `rh_floor_is_grain` | Given the hypotheses of the upstream lattice floor, the log-covolume of the original tuple lies above $-[2\delta+n'(b_s+b_d)+b_v]$ and below the supplied cap $c$. |
| `rh_star_is_squeeze` | Given the tuple, shortness, integrality, index, completion and height estimates used in the comparison, the index-corrected log-covolume lies between $d(H-3L)$ and $n(H-mR+L)+2\delta$. |
| `PrimonGas.energy_eq_log`, `PrimonGas.partition_eq_tsum_rpow` | Unique factorization turns a finitely supported prime occupancy into a positive integer. The state's total energy is its log and the real partition sum is the series $\sum_{n\ge1} n^{-\beta}$. |
| `PrimonGas.tsum_rpow_eq_zeta`, `PrimonGas.partition_eq_zeta` | For real $\beta>1$, the complex coercion of the series, equivalently of the occupation partition sum, is Mathlib's `riemannZeta (β : ℂ)`. |
| `PrimonGas.partition_hasProd`, `PrimonGas.partition_eq_euler` | In the same range, the real product of $(1-p^{-\beta})^{-1}$ over the primes converges to the partition sum and has that value. |

## Exact correspondence

For the untwisted tuple, `CovolumeLe` bounds each same-conjugate Gram determinant in the fixed rational metric. The proof pairs the conjugated coordinate vectors before taking the determinant. At the identity this is the pulse's ordinary Gram determinant. The existing uniform bound makes the set of magnitudes bounded above, and independence gives a nonzero determinant at the identity. Taking the log of the supremum therefore gives a real size $c_*$ with `CovolumeLe y c_*`. The bridge passes this exact cap to `New.TwistedLattice.covolume_add_index_nonneg`. It obtains the floor for $c_*$ directly. The cap calls `New.TwistedLattice.covolumeLe_of_normSqAt_le` on the same tuple and uses the same size. [TwistedLattice.lean](grh/src/New/Reduction/Lattices/TwistedLattice.lean)

Inside the arithmetic proof, `CovolumeLe.norm_map_det_gram_le` bounds algebraic conjugates of the original determinant by a mixed pairing. The bridge's supremum ranges over the determinants of the individual Hermitian Gram matrices. Interpreting their log determinants as Gaussian entropies would require an additional choice of probability model. [TwistedLattice.lean](grh/src/New/Reduction/Lattices/TwistedLattice.lean)

The arithmetic proof completes the tuple, uses an allowed twist at each finite place, and bounds the completed determinant using index losses at the place and its conjugate, the clearing factors, and the volume ratio. In the proof of `HeightLe.nonneg_of_one`, the rational norm of the common height multiplier has total log absolute value zero across its real and finite places. The inequality compares those actual log absolute values with their bounds. Individual places can have negative log terms. The two conjugate index losses, completion costs and volume height are allowances in the bound. [Heights.lean](grh/src/New/Reduction/Lattices/Heights.lean)

## Scope of the main inequality

Write $d$ for the target dimension, $H$ for `D.mainAmount`, $mR$ for `D.m * D.totalRemainder`, and $L$ for $fa\log^4 b$. The bridge takes the original tuple and the completed tuple as inputs. With the volume height $d(b+L-H)$, completion cost at most $db$, and $db\le dL$, the raw floor becomes $d(H-3L)$ after adding $2\delta$ to the record size. The proof takes $b_s=2x_1^2b^2$ and $b_d=b$ for the completion. Hadamard supplies the corresponding corrected cap $n(H-mR+L)+2\delta$. Comparing the two reproduces the inequality called `h_long` in `New.star_inequality`, with $\delta$ equal to `D.targetDim * indexPerDim`. The bridge invokes both lattice theorems and takes the estimates that instantiate them as hypotheses. [LongForms.lean](grh/src/New/Determinant/Twist/LongForms.lean), [MainInequality.lean](grh/src/New/Reduction/MainInequality.lean)

Tuple selection, index estimation, the construction of completion forms and twists, cancellation of $H$, and the final dimension and scale estimates remain in the upstream proof. The finite-cardinality collision theorem applies to finite record spaces. The determinant bridge uses complex-valued records and never uses that theorem. The real zeta identities apply only for $\beta>1$ and give no conclusion about zeros. The bridge makes no claim to explain or reprove RH. [Statements.lean](grh/src/Statements.lean)

## Verification

`lake exe cache get` succeeded for the pinned dependencies. `lake build PulseBridge` passed on Lean 4.35.0. A SHA-256 comparison of every file under `grh/src` matched the original copy.

`PulseBridge/Audit.lean` prints the axiom dependencies of all 18 bridge theorems and 8 upstream results. The build printed the following output.

```text
'PulseBridge.Pulse.direct_collapse_merges' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.Pulse.collapse_forces_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.GrainSqueeze.floor_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.GrainSqueeze.contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.gramPulse_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.conjugateGram_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.logCovolume_eq_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.covolumeLe_iff_logCovolume_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.rh_cap_is_hadamard' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.productFormula_zero_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.rh_floor_is_grain' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.rh_star_is_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.PrimonGas.energy_eq_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.PrimonGas.partition_eq_tsum_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.PrimonGas.tsum_rpow_eq_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.PrimonGas.partition_eq_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.PrimonGas.partition_hasProd' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.PrimonGas.partition_eq_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
'New.TwistedLattice.covolumeLe_of_normSqAt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'New.TwistedLattice.covolume_add_index_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'New.TwistedLattice.CovolumeLe.norm_map_det_gram_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'New.HeightLe.neg_le_of_norm_map_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'New.HeightLe.nonneg_of_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'New.log_product_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'zeta_eq_tsum_one_div_nat_add_one_cpow' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemannZeta_eulerProduct_hasProd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Order-difference columns

The following theorems are in the `PulseBridge` namespace. [OrderColumns.lean](grh/PulseBridge/OrderColumns.lean)

| Declaration | Statement |
| --- | --- |
| `commutator_column` | The difference between the identity and the commutator action equals the difference of the two multiplication orders applied to the common translate by the inverse of the reversed product. |
| `two_gen_kernel_trivial` | If both actions preserve norms and their only common fixed vector is zero, then $2I-\rho(a)-\rho(b)$ is injective. The proof uses the sum-of-squared-norms identity and applies to any complex inner-product space. |
| `exists_choice_linearIndependent` | Given a finite independent family of pairwise sums over a field, one summand can be chosen at each index so that the chosen family is independent. The proof expands a determinant by multilinearity. |
| `order_columns_full_rank` | Under the same two-action hypotheses, each independent column can be replaced by its difference under either action, with a choice for each column that preserves independence. |
| `bezout_span` | If two finite subgroup averages of coprime orders kill a vector, that vector lies in the integer span of its orbit differences. |

`lake build PulseBridge PulseBridge.Audit` passed on Lean 4.35.0 with the pinned Mathlib revision. The proofs have no `sorry`. The audit printed the following dependencies. [Audit.lean](grh/PulseBridge/Audit.lean)

```text
'PulseBridge.commutator_column' depends on axioms: [propext, Quot.sound]
'PulseBridge.two_gen_kernel_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.exists_choice_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.order_columns_full_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'PulseBridge.bezout_span' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the abstract algebraic steps. The specialization to the arithmetic lifts and the transfer of the replacement costs to the main inequality remain pen-and-paper.
