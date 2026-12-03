# Three-dimensional results in Lean 4

Sections 1–5 describe the original five checked results. The matrix identities hold over the rings specified below. The vector and jet classifications use the real vector space ℝ³, with vectors represented by three coordinates. The additional rungs below identify their hypotheses explicitly.

## 1. Matrix multiplication in one evaluation — PROVED

- `block_commutator` gives the whole commutator over a commutative ring, for blocks indexed by any finite type. Placing A in the upper-right block of P and B in the lower-left block of Z gives diagonal blocks AB and −BA in PZ − ZP. Both off-diagonal blocks vanish.
- `recover_twice` proves that adding AB − (AB)ᵀ to AB + (AB)ᵀ gives two copies of AB in every commutative ring. Division by two enters only in the real recovery statement.
- For real A and B embedded in ℂ, `physicalP_skew` and `physicalZ_skew` prove that both input matrices equal the negatives of their conjugate transposes. The upper-right and lower-left blocks of P are A and −Aᵀ. Those of Z are −(1−i)Bᵀ and (1+i)B. By `physical_block`, the upper-left output block is C = (1+i)AB − (1−i)(AB)ᵀ. By `physical_recovery`, each entry of AB is half the sum of the real and imaginary parts of the corresponding entry of C.
- `field_four_products` writes the pair ([P,W], [P,Z]) as two subtractions of the four products PW, WP, PZ and ZP. The sign convention throughout is [P,Z] = PZ − ZP.
- `triangle_conjugation` proves invariance of tr(XYZ) when each factor X is replaced by DXE, assuming ED = 1. `triangle_diagonal` and `triangle_permutation` specialize this to a diagonal of units and to any permutation matrix with its inverse.

## 2. Pointwise vector laws — PROVED

`no_pointwise_law` says that a bilinear map ℝ³ × ℝ³ → ℝ³ commuting with every determinant-one matrix is zero. Equivariance uses ordinary matrix-vector multiplication in all three slots. For diag(2,2,¼), the products of two input weights are 4, ½ and 1/16. None is an output weight. Applying equivariance to pairs of coordinate vectors therefore kills every coefficient. The reusable lemma `bilinear_zero_of_weights` proves this coefficient argument over any field.

`scalar_product_relabelling` gives the scalar contrast. For any map φ and any two functions into a type with multiplication, (fg) ∘ φ = (f ∘ φ)(g ∘ φ). Invertibility and volume preservation are unnecessary here.

## 3. First-order laws — PROVED

`first_order_equivariant_iff` classifies real bilinear maps L(a,M) from a vector and a 3 × 3 matrix to a vector. Equivariance under a ↦ ga, M ↦ gMg⁻¹ and output ↦ gL(a,M), for every g in SL(3,ℝ), is equivalent to the existence of fixed real α and β with

    L(a,M) = α Ma + β tr(M) a     for every a and M.

The proof writes L(a,M) = T(M)a. Subtracting the conjugation identities for opposite elementary shears shows that T preserves commutators with each off-diagonal matrix unit. The two shears in the complementary coordinate plane force T(E₀₀) to have the form αE₀₀ + βI. Commutators with off-diagonal units then determine T on every matrix unit.

`first_order_trace_free` gives a single α such that L(a,M) = α Ma for every trace-free M. For trace-free first jets A and B, `first_order_antisymmetrization` gives L(a,B) − L(b,A) = α(Ba − Ab). The input L in both results is defined on all matrices.

## 4. Higher-order laws — PROVED

An order-r homogeneous jet has one real coefficient for each vector component b and triple n of nonnegative exponents summing to r. This is the monomial model of V ⊗ Symʳ(V*). The vector input and output both transform by ordinary matrix multiplication.

For a nonzero real t and integers d₀ + d₁ + d₂ = 0, the diagonal entries `t^(dᵢ)` have product one. The coefficient of e_b xⁿ scales by t to the power d_b − ∑ nᵢdᵢ. For d = (1,1,−2), each dᵢ is 1 modulo 3. The difference between the combined input exponent and the output exponent is consequently 1 − r modulo 3. At t = 2, unequal exponents give unequal weights. `no_higher_law_of_mod` proves that diagonal equivariance alone forces L = 0 whenever r % 3 ≠ 1. `no_second_order_law` and `no_third_order_law` give the two stated orders.

The full SL(3,ℝ) statement treats a jet J as a vector polynomial P. A transformed table J′ represents the change of variables by g when P′(gx) = gP(x) for every x. Equivariance requires L(ga,J′) = gL(a,J) for every such pair. `evalJet_diagonal` verifies this polynomial identity for the diagonal weights, so `no_higher_sl_law_of_mod` proves vanishing for full SL equivariance. Its concrete instances are `no_second_order_sl_law` and `no_third_order_sl_law`.

## 5. The vector-field bracket — PROVED

`bracketLaw` is a real bilinear map from two differentiable vector fields on ℝ³ to a vector-valued function. `bracketLaw_apply` identifies it with Mathlib’s `VectorField.lieBracket`. By `bracket_relabelling`, pulling the bracket back by a C² change of coordinates gives the bracket of the two pulled-back fields. It specializes Mathlib’s `VectorField.pullback_lieBracket`, whose statement with Mathlib’s total pullback applies to any C² map, including every C² diffeomorphism.

`bracket_constant` gives [const a,V](x) = DV(x)a. `bracket_constant_matrix` identifies this with the standard-coordinate derivative matrix applied to a, matching the first contraction in rung 3.

## A. Cuts do not fix the whole — PROVED

Over any field `K` and finite index type `ι` with decidable equality (in particular `Fin n`), `Whole/CutsVsWhole.lean` proves that the three linear slices of `n × n` matrix multiplication all have exact rank `|ι|` times the matrix rank, hence at least `|ι|` whenever the slicing matrix is nonzero:

- `matLeftMul_rank` and `matLeftMul_rank_ge` prove `finrank (range (B ↦ A * B)) = |ι| * rank A ≥ |ι|` for `A ≠ 0`, by identifying the range column-by-column with `ι → range A.mulVecLin`.
- `matRightMul_rank` and `matRightMul_rank_ge` prove the same for `A ↦ A * B` via transposition.
- `matTraceSlice_eq_comp`, `matTraceSlice_rank`, and `matTraceSlice_rank_ge` prove the same for the trilinear trace slice `A ↦ (B ↦ tr(ABZ))` viewed as a linear map `M → M*`, by factoring it through the injective trace pairing `matTraceDual` composed with `matLeftMul Z`.

For the diagonal (pointwise) law `diagLaw ι K` on `ι → K`, `diagLaw_single_ne_zero` and `diagLaw_single_rank` prove that fixing the first input to `Pi.single i 1` produces a nonzero linear slice of rank `1`.

`cuts_do_not_fix_whole` deduces that for every field `K` and every `n ≥ 2`, there are no linear maps `P, Q : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin (n * n) → K)` and `R : (Fin (n * n) → K) →ₗ[K] Matrix (Fin n) (Fin n) K` satisfying `A * B = R (P A * Q B)` for all `A, B`. Setting `B = 1` forces `P` to be injective, hence surjective by equality of `finrank`; pulling back `Pi.single 0 1` yields a nonzero `A` whose left-multiplication slice factors through a rank-one map, contradicting `n ≤ finrank (range (matLeftMul A))`.

For the equal-cut fact, `unital_flattening_ranks` proves that every finite-dimensional unital bilinear law over `K` has all three flattening ranks equal to its dimension: `flattening₁` (`U → Hom(V, W)`), `flattening₂` (`V → Hom(U, W)`), and the dual third flattening `flattening₃` (`W* → Hom(U, V*)`) are injective, and the primal third flattening `flattening₃Primal` (`TensorProduct.lift : U ⊗ V → W`) is surjective. `matrix_mul_flattening_ranks` and `diag_law_flattening_ranks` instantiate this to show that both `n × n` matrix multiplication and the diagonal law on `Fin (n * n) → K` have all three flattening ranks equal to `n * n`. Nothing in Rung A remains a hand proof.

## B. The separating test — PROVED

In `Whole/SeparatingTest.lean`, `separatingTest M0 M1 M2` is defined as `M1 * adjugate M0 * M2 - M2 * adjugate M0 * M1` for square matrices indexed by any finite type `ι` with decidable equality over a commutative ring `R`.

- `mul_adjugate_mul_of_diagonal` and `separatingTest_simultaneous_diagonal` prove over every commutative ring `R` that if `M i = U * diagonal (d i) * V` for `i = 0, 1, 2` with arbitrary (possibly singular) square matrices `U, V`, then `separatingTest (M 0) (M 1) (M 2) = 0`. Using `adjugate_mul_distrib`, `mul_adjugate`, `adjugate_mul`, and `adjugate_diagonal`, both terms reduce to `(det U * det V) • (U * (diagonal (d 1) * adjugate (diagonal (d 0)) * diagonal (d 2)) * V)` because diagonal matrices commute.
- `continuous_separatingTest` proves continuity of the separating test in the matrix entries over any topological commutative ring. `separatingTest_limit` (for any Hausdorff topological commutative ring) and `separatingTest_limit_real` (over `ℝ`) prove that if sequences of simultaneously diagonalizable triples `Mseq k i = U k * diagonal (d k i) * V k` converge entrywise to `(M 0, M 1, M 2)`, then `separatingTest (M 0) (M 1) (M 2) = 0`.
- Defining `leftMulMatrix X` as the matrix of `B ↦ X * B` in the standard basis `Matrix.stdBasis` of matrix units (`leftMulMatrix_apply`, `leftMulMatrix_one`, `leftMulMatrix_mul`, `leftMulMatrix_sub`), `separatingTest_witness_eq` computes the separating test on the `4 × 4` left-multiplication slices `(L I, L E₁₂, L E₂₁)` of `2 × 2` matrix multiplication over any commutative ring `R` and identifies it as `+ L (E₁₁ - E₂₂)`. `separatingTest_witness_entry` proves that its `(E₁₁, E₁₁)` entry equals `1`, so `separatingTest_witness_ne_zero` (instantiated to `ℤ` and `ℚ` as `separatingTest_witness_int_ne_zero` and `separatingTest_witness_rat_ne_zero`) proves it is nonzero. Combining the limit theorem with the real witness, `witness_not_limit_of_simultaneous_diagonal` proves that `(L I, L E₁₂, L E₂₁)` cannot be obtained even as an entrywise limit of simultaneously diagonalizable triples over `ℝ`. Nothing in Rung B remains a hand proof.

## Objections (`Whole/Objections.lean`) — PROVED

| Rung | Theorem | Statement |
| --- | --- | --- |
| 1 | `clockEquiv_symm` | `ClockEquiv X Y → ClockEquiv Y X` for nonzero per-part gauge rescalings `Y i j = u i * X i j / u j`. |
| 1(a) | `clockEquiv_iff_triangles` | For `n ≥ 1` and everywhere-nonzero `X, Y : Fin n → Fin n → ℂ` with `X i i = Y i i`, `ClockEquiv X Y` iff `X 0 i * X i j * X j 0 = Y 0 i * Y i j * Y j 0` for all `i, j`. |
| 1(b) | `clockEquiv_entry_not_invariant` | For `n ≥ 2`, everywhere-nonzero `X`, and `i ≠ j`, there exists everywhere-nonzero `Y` with `ClockEquiv Y X` and `Y i j ≠ X i j`. |
| 2 | `sideExp_of_balance` | For `α > 1 / 3`, `(2 * α - 2 / 3) * s = 1` implies `s = sideExp α = 3 / (6 * α - 2)`. |
| 2 | `sideExp_one` | `sideExp 1 = 3 / 4`. |
| 2 | `cellExp_eq_mul_sideExp` | `cellExp d α = d * sideExp α`. |
| 2(a) | `cellExp_diffusive_iff` | For `d : ℕ`, `cellExp d 1 = 9 / 4 ↔ d = 3`. |
| 2(b) | `cellExp_threeD_iff` | For `α : ℚ` with `α > 1 / 3`, `cellExp 3 α = 9 / 4 ↔ α = 1`. |
| 2(c) | `cellExp_families` | `cellExp 3 α = 9 / (6 * α - 2)` and `cellExp d 1 = 3 * d / 4`. |
| 2(c) | `cellExp_counterexamples` | `cellExp 3 2 = 9 / 10` and `cellExp 2 1 = 3 / 2`. |
| 3 | `polarize_quadPlusLinear` | For `F x = B x x + L x`, `F (x + y) - F x - F y = B x y + B y x` for all `x, y`. |
| 3 | `symBilinearOfQuad_eq` | The half-polarisation `symBilinearOfQuad B L` equals `symBilinear B`. |
| 3 | `symBilinearOfQuad_indep_linear` | On a finite-dimensional real space `V`, `symBilinearOfQuad B L₁ = symBilinearOfQuad B L₂`. |
| 3 | `symTensor_indep_linear` | The tensor map `TensorProduct.lift (symBilinearOfQuad B L)` and every invariant of the symmetric bilinear part (rank, excess) are independent of `L`. |
| 4 | `triple_sum_factor` | `∑ i, ∑ j, ∑ k, f i * g j * h k = (∑ i, f i) * (∑ j, g j) * (∑ k, h k)`. |
| 4 | `ohmic_triangle_factor` | `∑ i, ∑ j, ∑ k, (u i - u j) * (v j - v k) * (w k - w i)` equals the explicit 8-term alternating sum of single-index sum products. |
| 4 | `ohmic_triangle_sum_zero` | `∑ i, ∑ j, ∑ k, (u i - u j) * (v j - v k) * (w k - w i) = 0`. |

## What remains a hand proof

- For orders r ≥ 4 with r ≡ 1 modulo 3, the diagonal obstruction leaves possible coefficients. The referee’s full SL(3) highest-weight decomposition, which rules them out, remains a hand proof.
- The jet results use the full spaces of matrix or polynomial coefficients. Extending an operator defined only on divergence-free jets to those spaces by an equivariant complement remains a representation-theoretic step.
- Passing from a diffeomorphism-equivariant bidifferential operator on a curved volume three-manifold to the homogeneous jet laws requires volume coordinates, extension of local volume-preserving germs, and translations to make coefficients constant. Straightening a nonvanishing first input by a volume-preserving flow box and passing to its zero set are also hand proofs. These remain hand proofs because Mathlib lacks the differential-geometric volume-coordinate and flow-box theorems they need.
- Rung 1 verifies algebra for independent matrix blocks. The choice of fluid model and inertia, odd-size padding, convergence of trajectories of the matrix models (which requires PDE regularity and convergence results not present in Mathlib), and the paper’s complexity and asymptotic exponent arguments lie outside these identities.
## Builder 28, rung C — homogeneous and divergence-free jets

For every natural order r ≠ 1, `no_higher_sl_law` proves that every SL(3,ℝ)-equivariant bilinear law on a vector and a homogeneous vector jet is zero. For r ≥ 4 the weights (2,−1,−1) kill all jets v x₀ʳ. A determinant-one triangular change of variables carries this to v (w·x)ʳ when w₀ ≠ 0. The multinomial formula and polynomial identity theorem recover every monomial coefficient from these evaluations.

`jetDivergence` differentiates each component in its own variable and adds the results. A table is divergence-free when the resulting polynomial vanishes at every point. At order one, `first_solenoidal_law` classifies a law defined on this kernel as α M a. Its extension uses the explicit projection M ↦ M − tr(M) I / 3. At every order r the polynomial projection P ↦ P − x div(P)/(r+2) fixes the divergence kernel. Euler’s homogeneous polynomial identity proves the projection has zero divergence, and the chain rule gives invariance of the Jacobian trace under relabelling. `solenoidal_extension` therefore extends each equivariant law from the kernel to all jets. `no_higher_solenoidal_law` proves vanishing for r ≠ 1 with equivariance as its only hypothesis on the law.

## Builder 28, rung D — side ⌊N/2⌋ for the matrix fluid

The relevant proposition of the note is **Side ⌊N/2⌋**, parts (a)–(e). Here m is the side of the recovered square. The following bounds hold for arbitrary size, including the unused row and column when N is odd.

- **One evaluation and polarization.** Given a lift on disjoint index sets, `sideLift_one_evaluation` recovers XY over any commutative ring. It places Y in the J,J block, subtracts the I,J block of its Laplacian from X, lifts the difference, and reads the negative commutator. If the inverse Laplacian recovers a potential modulo scalar matrices, `sideLift_field_restriction` provides linear input and output maps for both the one-evaluation identity and the polar restriction in Theorem A(i).
- **Part (a), both odd-size stencils.** For N = 2m+1, the lift on even rows and odd columns exists for any diagonal multiplier and backward shift if the forward coefficients on the target are nonzero. The proof embeds the free block at (2i+1,2j+2) and proves injectivity by induction on the row. `odd_torus_half_side` takes shift weights −1. `odd_sphere_half_side` and its complexification use the Hoppe–Yau ladder coefficients and prove their nonvanishing.
- **Parts (b) and (c), centered Fourier symbol.** `centeredLaplacian` uses the inverse finite Fourier transform of the centered squared-frequency symbol on each difference diagonal. `odd_centered_half_side` constructs the lift for any two injections at odd size. Reduction at a primitive root in characteristic two turns every cleared off-block minor into a Cauchy determinant, and cyclotomic divisibility lifts nonvanishing to ℂ. `even_centered_half_side` proves the lift for consecutive halves at every positive even size. A half-step rotation puts the target and free sites on opposite open semicircles. Stereographic projection turns their squared kernel into a real reciprocal-power matrix up to invertible diagonal factors. Iterated Rolle’s theorem proves that every such separated square minor is nonsingular. Both proofs include the free-site count and the linear solve on each diagonal.
- **Part (d), even-size torus.** For N = 2m with m odd, `even_standard_torus_half_side` gives the lift in the standard basis. For m even, `weyl_shift_basis` constructs the orbit basis from the Weyl relation and the period of the shift. `weyl_conjugation_stencil` computes the four conjugations in this basis. `odd_difference_phase` proves the required m-th power equals −1, and `twisted_torus_half_side` solves each cyclic system and assembles the lift.
- **Part (e), even-size sphere.** In the polynomial spin representation of degree 2m−1, `hermite_samples_bijective` proves that the tangent and value coordinates at m distinct nodes form a basis. `perturbed_spin_block` computes the upper-right block after adding ε times the next tangent to each value column. The unperturbed compression acts diagonally by (tᵢ−tⱼ)². On its kernel, the first derivative has nonzero diagonal entries because each tangent cardinal polynomial has nonzero second derivative at each other node. `even_sphere_cyclic_half_side` proves that for m ≥ 2 every parameter outside a finite set gives the half-size lift. The theorem allows arbitrary far-left and far-right Casimir terms, which vanish in the selected block.

Together these check the algebraic half-size constructions (a)–(e) of Proposition **Side ⌊N/2⌋** in the stated matrix and polynomial models. `spin_monomials` computes the three generators on monomials. `spin_scale_intertwines` gives an invertible diagonal change to the normalized square-root ladder matrices. For Theorem A(ii), `side_polar_product_count` gives two separated products per quadratic product. The identification of the minimum quadratic product count with the rational straight-line-program cost uses Strassen’s normalization theorem from the note and remains external. Convergence of matrix trajectories remains a hand proof because it requires analytic PDE estimates beyond these finite identities.

## Builder 28, rung E — the equal-time record

`record_finite_bounds` proves both real linear restrictions in Proposition 8 of the BioSystems manuscript, using the rectangular-grid construction from Pass Z. The vertex uses the cube |kᵢ| ≤ K and the Fourier symbol of the Leray projection applied to the divergence of u⊗v + v⊗u. Both independent inputs and the output belong to the same real space of conjugate-symmetric, divergence-free Fourier tables. Every real product-channel vector decodes into this space, including at the zero mode.

- **Upper bound.** No frequency p+q−k in the quadrature sum aliases a nonzero multiple of 3K+1. Orthogonality therefore recovers the exact Fourier convolution. Each of the (3K+1)³ sites uses three direct component products and three products of pairwise sums. All six channels are real. Their linear recombination recovers every symmetric flux entry, giving M = 6(3K+1)³.
- **Lower bound.** For K ≥ 1, set h₁ = ⌊(K−1)/4⌋ and h₂ = h₃ = ⌊K/2⌋, with mᵢ = 2hᵢ+1. The largest admissible odd grid sides give q = m₁m₂(m₃−1). Filling the missing plane makes every vertical sum zero. Fourier interpolation and the vertical antiderivative give two divergence-free velocities. The mask (1−cos(m₁x₁))/m₁² introduces three frequency shifts. All interacting frequencies fit the output cutoff. At a retained site the three phases agree, pressure cancels from the third curl component, and the second difference of its quadratic symbol gives exactly the prescribed product. K = 0 gives the empty lower diagonal.
- **Rank and asymptotics.** A restriction to d separated products implies q ≤ d. The exact leading constants in units of K³ are 1/2 below and 162 above. With K = ⌊c Re^(3/4)⌋ and c > 0, `k41_maximal_record_side` proves that the logarithmic exponent of the largest embedded square matrix side is 9/(4ω), assuming the defining real matrix-rank limit with positive exponent ω. `record_side_nine_fourths` gives exponent one when the assumed limit is 9/4. K41 and the numerical value of ω are inputs. No dynamics or time evolution enters these finite Fourier statements.

## What remains a hand proof

- Passing from a diffeomorphism-equivariant bidifferential operator on a volume manifold to the homogeneous jet laws requires volume coordinates, extension of local volume-preserving germs, and translations to make coefficients constant. Straightening a nonvanishing first input by a volume-preserving flow box and passing to its zero set are also hand proofs. The required volume-coordinate and volume-preserving flow-box results are unavailable in this development. These steps are needed to conclude that every such operator on divergence-free fields on a connected closed volume three-manifold is a constant multiple of the Lie bracket.
- The original two-block theorem concerns independent potentials. The side-length and equal-time results above specify their own operators, index sets and exponent hypotheses.

## Unification results and scope

### Jacobson’s equation of state

`Unification.Jacobson` and `Unification.Geometry` formalize the logical structure of Jacobson’s 1995 argument. The null-cone algebra, pointwise contracted Bianchi identity in normal coordinates, and Raychaudhuri focusing at equilibrium pencils are proved. The pencils have zero expansion, shear and twist on the screen. Heat flux, Unruh temperature, entropy density and Clausius balance enter as structure fields. The field-level argument also uses the chart-to-global fields `div_in_frame`, `dtrace_in_frame` and `div_scalar_metric`, stress-energy conservation and `connected_const`. The shared positive pencil weight cancels between heat and area. The gravitational coupling is `2π/(ħη) = 8π G_N` with `G_N = 1/(4ħη)`. [Jacobson 1995](https://arxiv.org/abs/gr-qc/9504004)

The flat witness supplies a constant Minkowski metric, normal frames, constant null congruences and pencils satisfying Clausius for every positive pencil weight. The abstract field operators in this witness use base-point differences and normalized tensor traces. Both chart identities hold because the local Ricci curvature and its scalar trace vanish. Vacuum realizes `T = 0` and `Λ = 0`. Constant stress-energy `T = σG` realizes `Λ = 2πσ`.

### Hinges, bridges and continuum records

The H1 witness uses the six-mode Navier–Stokes truncation and `ceil(Re^(9/4))` record cells at every positive Reynolds number. The H2 witness projects its real solenoidal Fourier state onto one real transverse coefficient. H1 triangle content forces at least three separated products in a border-rank bound on the witness slices. The H2 code dimension is at most two. Pointwise rate-independence comes from reparametrization of the code map.

`unification` conjoins four conclusions under shared hypotheses. Its gravity conjunct derives Einstein’s equation from the horizon balance. The separate `bridge_three_horizon_gravity` proves the equivalence. The simultaneous-diagonal limit obstruction is available separately as `H1.not_limit_of_simultaneous_diagonal`. The boost group results concern collinear boosts in 1+1 and the fixed x-axis in 1+3.

The infinite Fourier and infinite matrix laws each have infinite border rank. The finite Zeitlin brackets contain finite matrix multiplication by restriction. For any given heat and time bounds, a single finite Fourier truncation exceeds both bounds for adequate separated-product records on a bounded-rate channel. Linear synchronisation preserves infinite border rank and separating witnesses. The registrar’s empty record has zero heat.

## Verification

Run `./verify.sh` with the pinned Lake cache in place. It builds the library and scans sources for forbidden proof shortcuts. It checks Whole’s declared theorems and lemmas against `Audit.lean` and generates one Lean audit command per Unification theorem or lemma, including private declarations. The totals count unique theorem names.

| Library | Unique theorems checked before | Unique theorems checked after |
| --- | ---: | ---: |
| Whole | 239 | 239 |
| Unification | 728 | 889 |

The previous Unification summary counted 727 printed entries. That included four definitions and omitted five audited private theorems. The revised audits allow only `propext`, `Classical.choice` and `Quot.sound`.
