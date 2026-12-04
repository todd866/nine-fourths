# CI5 review: `InverseDivergence.lean`

Review of `lean/mathlib/Unification/ConvexIntegration/InverseDivergence.lean` as it stands after both passes recorded in `turbulence-ninefourths/docs/CONVEX_INTEGRATION_BLUEPRINT.md`. The 4 Dec module note covered the first pass only.

No `sorry`, `admit`, or `native_decide`. The `#print axioms` lines are in the file; this pass did not execute them. A second model was not called: the task forbids external services. `lake build` was not run: the pinned Mathlib is fetched from GitHub.

Hand check: the symbol identity, the squared Frobenius formula, the trace, Hermitian symmetry of the symbol, and the ratio of the period-`2π` symbol to this one, on nine pairs `(ξ, v)` including a complex vector in dimension 3. Integer cases came out exact. The largest absolute residual was `1.4×10⁻¹⁶` on the squared norm and `1.2×10⁻¹⁶` on the divergence identity. A centred difference recovered `∂_x e^{2π i ξ x} = 2π i ξ e^{2π i ξ x}` and `∂_x e^{i k x} = i k e^{i k x}`.

A docstring defect is recorded below and does not change a theorem verdict. Hollow would mean an unsatisfiable hypothesis or a definition that forces the claim.

## Verdicts

| Theorem | Verdict |
|---|---|
| `inverseDivergence_transpose` | SOUND |
| `inverseDivergence_traceless` | SOUND |
| `div_inverseDivergence` | SOUND |
| `div_inverseDivergence_eq` | SOUND |
| `inverseDivergence_l1_estimate` | SOUND |
| `eval_periodic`, `evalV_periodic` | SOUND |
| `hasDerivAt_eval_line` | SOUND |
| `norm_eval_le`, `norm_evalVec_le` | SOUND |
| `frob_evalMat_le` | SOUND |
| `frob_evalMat_inverseDivergence_le` | SOUND |
| `inverseDivergence_real` | SOUND |
| `divVec_real` | SOUND |
| `conj_eval`, `conj_evalVec` | SOUND |
| `frob_symGradCoeff_sq` | SOUND |
| `frob_symGradCoeff_divfree` | SOUND |
| `inverseDivergence_l1_estimate_divfree` | SOUND |
| `frob_evalMat_inverseDivergence_le_divfree` | SOUND |
| `frob_symGradCoeff_parallel` | SOUND |
| `norm_symGradCoeff_mulVec`, `opNorm_symGradCoeff` | SOUND |
| `hasDerivAt_evalV_line`, `hasDerivAt_evalVec_line` | SOUND |
| `hasDerivAt_div_evalMat` | SOUND |
| `evalVec_div_inverseDivergence` | SOUND |
| `divVec_eq_zero_iff` | SOUND |

## Symbol

On `(ℝ/ℤ)^d` the phase is `e^{2π i ξ·x}` (`eval`, `phase`). Then `∂_j` multiplies coefficients by `2π i ξ_j`, `Δ` multiplies by `-4π²|ξ|²`, and `Δ⁻¹` multiplies by `-1/(4π²|ξ|²)`. Solving `Δu = f` and setting `R = ∇u + (∇u)ᵀ` gives

`R̂(ξ)_{ij} = -i (ξ_i v_j + v_i ξ_j) / (2π |ξ|²)`,

with `v = f̂(ξ)`. That is `symGradCoeff`. The pairing in the divergence is the bilinear sum `ξ·v = ∑_i ξ_i v_i` (`dotC`), the same sum as `divVec`.

Contract the first index with `2π i ξ`. For `ξ ≠ 0`,

`∑_i 2π i ξ_i R̂(ξ)_{ij} = v_j + (ξ·v) ξ_j / |ξ|²`.

The longitudinal term is `∇(Δ⁻¹ div f)` at that frequency. So `div ℛ f = f + ∇(Δ⁻¹ div f)` whenever this is applied modewise. At `ξ = 0` the symbol is defined to be `0` (`symGradCoeff_zero_freq`; in the field arithmetic the denominator `0` inverts to `0`). The right-hand side at frequency `0` is `f̂(0)`. The two sides agree exactly when `f̂(0) = 0`. That is the hypothesis of `div_inverseDivergence`.

`ξ ⊗ v + v ⊗ ξ` is symmetric, so `inverseDivergence_transpose` holds for every `f`. The trace at `ξ ≠ 0` is `-i (ξ·v) / (π |ξ|²)`. It vanishes exactly when `ξ·v = 0`, which is `divVec f = 0` (`divVec_eq_zero_iff`). `inverseDivergence_traceless` is that case. A field that is only mean-zero stays symmetric, and its trace is the longitudinal expression above. The blueprint record states this correction. The wave-1 bullet still says that mean-zero alone gives a traceless field with `div ℛ f = f`.

`negLaplaceInv` multiplies by `-1/(4π²|ξ|²)`, which is `Δ⁻¹` for the symbol `-4π²|ξ|²`. `div_inverseDivergence` uses it under that name. The docstring calls the same definition the inverse of `-Δ` and “division by `4π²|ξ|²`”.

Concrete modes, `ξ = (1,0)`:

- `v = (1,0)`. `R̂ = -i/(2π) · diag(2, 0)`. Frobenius norm `1/π`. Trace `-i/π`. Divergence coefficient `(2, 0) = v + ξ`.
- `v = (0,1)`. `R̂ = -i/(2π) · [[0,1],[1,0]]`. The `(0,1)` entry is `-i/(2π) ≠ 0`. Frobenius norm `1/(π √2)`. Trace `0`. Divergence coefficient `(0,1) = v`.

## Constants

`|ξ ⊗ v + v ⊗ ξ|_F² = 2|ξ|²|v|² + 2|ξ·v|²` for real `ξ` and complex `v`. The prefactor has modulus `1/(2π|ξ|²)`, so

`|ℛ̂(ξ) v|_F² = (|ξ|²|v|² + |ξ·v|²) / (2π² |ξ|⁴)`.

This is `frob_symGradCoeff_sq`. The same nine pairs match a direct sum of squared moduli.

Since `|ξ·v| ≤ |ξ| |v|`, the numerator is at most `2|ξ|²|v|²`, and

`|ℛ̂(ξ) v|_F ≤ |v| / (π |ξ|)`.

Equality holds when `v` is a complex multiple of `ξ`. `frob_symGradCoeff_parallel` takes `v_i = ξ_i`, so `|v| = |ξ|` and `|ξ·v| = |ξ|²`, and the squared formula collapses to `1/π²`. The lemma states the positive square root `1/π`. The general bound on this same vector is `|v|/(π|ξ|) = 1/π`. The value `1/π` is the ratio `|ℛ̂| · |ξ| / |v|`, and for this vector it is also the Frobenius norm itself. The same norm `1/π` comes out for `ξ = (2,0)` and for `ξ = (1,-1,0)`.

`inverseDivergence_l1_estimate` sums the modewise bound and replaces each `|ξ|` by a lower bound `μ`. If every occupied frequency has `|ξ| = μ` and each coefficient is parallel to its frequency, every step is equality, so `1/(π μ)` is sharp for the `ℓ¹` sum. One such mode has `f̂(0) = 0` and positive `ℓ¹` norm.

If `ξ·v = 0`, the squared formula loses the second term and

`|ℛ̂(ξ) v|_F = |v| / (√2 π |ξ|)`

for every such coefficient, not only some of them. `frob_symGradCoeff_divfree` records `≤`. Substituting `dotC ξ v = 0` into `frob_symGradCoeff_sq` gives equality. `inverseDivergence_l1_estimate_divfree` and `frob_evalMat_inverseDivergence_le_divfree` inherit the constant `1/(√2 π μ)`. It is sharp for a single occupied frequency of length `μ` orthogonal to its coefficient: `ξ = (1,0)`, `v = (0,1)`, both sides `1/(π √2)`.

The parallel witness is longitudinal, so it is the sharpness witness for `1/π` over all coefficients. On divergence-free coefficients the sharp constant is `1/(√2 π)`, and `1/π` is a valid larger constant.

`frob_evalMat_le` is the triangle inequality for `∑_ξ e^{2π i ξ·x} R̂(ξ)`, using `|e^{2π i ξ·x}| = 1`. Composed with the coefficient bound, `frob_evalMat_inverseDivergence_le` is the pointwise bound `‖(ℛ f)(x)‖_F ≤ ‖f‖_{ℓ¹}/(π μ)`. For one mode the phase has modulus one, so the value is constant and equals the coefficient norm. For a real pair the two modes align. Take `ξ = (1,0)`, `v` real, coefficients `v` at `ξ` and `v` at `-ξ` (real `v` is its own conjugate). Then `ℛ̂(-ξ) = -ℛ̂(ξ)` and

`R(x) = 2 i sin(2π ξ·x) ℛ̂(ξ)`.

The supremum of the Frobenius norm is twice one mode. The `ℓ¹` norm is also twice one mode, at the same `|ξ|`. Both the general bound `2/π` and the divergence-free bound `√2/π` are attained at `ξ·x = 1/4`. Reality does not blunt either constant. The Lean file proves the inequalities and the single-mode equality `frob_symGradCoeff_parallel`. The two-mode attainment is this calculation.

`norm_eval_le` and `norm_evalVec_le` are the same triangle inequality for the field itself: `|f(x)| ≤ ‖f‖_{ℓ¹}`. A single mode of modulus one attains it.

## Evaluated derivatives

`hasDerivAt_eval_line` and `hasDerivAt_evalV_line` differentiate `s ↦ e^{2π i ξ·(x + s e_i)}` and recover the factor `2π i ξ_i` that `deriv` inserts. `hasDerivAt_evalVec_line` is the vector case.

`divMat` contracts the first index: `(div R)_j = ∑_i ∂_i R_{ij}`. `hasDerivAt_div_evalMat` is the chain rule for that sum. The map it differentiates is `s ↦ ∑_i u_i(x + s e_i)_j` at `s = 0`, where `u_i` is built by `colPoly`. `colPoly` reads `R_{ij}` (first index `i`). The derivative at `0` is `∑_i ∂_i R_{ij}(x)`, which is `eval` of `divMat`. The docstring of `colPoly` calls this the `i`-th column.

`evalVec_div_inverseDivergence` transports `div_inverseDivergence_eq` through `evalV`: for `f̂(0) = 0` and `div f = 0`, the evaluated formal divergence equals the evaluated field. Together with `hasDerivAt_div_evalMat` this is the pointwise identity `div(ℛ f)(x) = f(x)`. The Helmholtz form with the gradient correction is proved on coefficients (`div_inverseDivergence`) and is not reassembled as one evaluated-field theorem.

`eval_periodic` and `evalV_periodic` shift `x` by an integer vector `m ∈ ℤ^d`. The exponent changes by `2π i` times an integer.

## Reality

`IsReal` is `f̂(-ξ) = conj f̂(ξ)`, and likewise `IsRealVec` and `IsRealMat`. The zero field inhabits all three. So does a nonzero field: coefficients `e_2` at `±e_1` in dimension at least 2, or `e_1` at `±e_1`. For real `v`, `symGradCoeff(-ξ)(v) = conj(symGradCoeff ξ v)`. On `ξ = (1,0)`, `v = (1, i)` the same identity has residual `0`. `inverseDivergence_real` and `divVec_real` are that conjugation. Neither hypothesis forces the zero field, and `ℛ` of either nonzero example is nonzero.

`conj_eval` is the usual folding of the sum onto `±ξ`. `conj_evalVec` applies it componentwise. `IsRealMat` says each entry family is `IsReal`, so `conj_eval` makes each entry of `evalMat` real. That last sentence is not a named lemma.

## Operator norm

`symGradCoeff ξ v` acts by

`w ↦ c ((ξ·w) v + (v·w) ξ)`, `c = -i / (2π |ξ|²)`.

Cauchy–Schwarz and the triangle inequality give `‖ℛ̂(ξ) v‖_{op} ≤ |v|/(π|ξ|)`. That is `norm_symGradCoeff_mulVec` and `opNorm_symGradCoeff`.

The constant is attained. For `v` parallel to `ξ` and `w` parallel to `ξ`, the two summands are parallel and the triangle inequality is equality, and the operator norm equals `|v|/(π|ξ|)`. For `ξ = (1,0)`, `v = (1,0)` this is `1/π`, in agreement with the singular value.

For `ξ·v = 0` the eigenvalues of `ξ ⊗ v + v ⊗ ξ` on `span{ξ, v}` are `±|ξ||v|`. Multiplying by `|c|` gives operator norm `|v|/(2π|ξ|)`. The proved bound `1/π` is twice this value. The theorem states the larger constant, which is what the blueprint records. The factor-two improvement on divergence-free fields is not a lemma.

## Vacuity

The symbol at a nonzero frequency is injective: the squared formula is at least `|v|² / (2π²|ξ|²)`. A nonzero coefficient produces a nonzero matrix. `ℓ¹` is the sum of Euclidean norms over the exact support (`ξ ∈ supportFinset f` if and only if `f̂(ξ) ≠ 0`), so the norm of a nonzero polynomial is positive.

In dimension 1, `ξ v = 0` and `ξ ≠ 0` force `v = 0`. A divergence-free trigonometric polynomial is a constant, and the hypothesis `|ξ| ≥ μ > 0` then forces the zero field. `div_inverseDivergence_eq`, `inverseDivergence_traceless`, and `inverseDivergence_l1_estimate_divfree` are the identity `0 = 0` in dimension 1. In dimension at least 2 the transverse mode `ξ = e_1`, `v = e_2` is divergence-free, mean-zero, high-frequency, and `ℛ` of it is the nonzero matrix above. The bound is vacuous where a divergence-free high-frequency field cannot exist.

`f̂(0) = 0` is a condition on one coefficient. The file contains no integral. For this phase, that coefficient is the mean against probability Haar on `(ℝ/ℤ)^d`; the identification is not proved here. The blueprint already records that gap. High frequency `|ξ| ≥ μ > 0` implies it, because the zero frequency fails the inequality.

## What CI7 can take

CI7, as specified, needs an `ℓ¹` or supremum bound on `ℛ` of a real high-frequency field, and the torus convention of this module.

Present, for every dimension:

- `ℓ¹` of Frobenius norms: `inverseDivergence_l1_estimate`, constant `1/(π μ)`, and `inverseDivergence_l1_estimate_divfree`, constant `1/(√2 π μ)`, under `ξ·f̂(ξ) = 0`.
- Pointwise Frobenius norm: `frob_evalMat_inverseDivergence_le` and `frob_evalMat_inverseDivergence_le_divfree`. Either one is a supremum bound.
- Reality of coefficients: `inverseDivergence_real`. The bounds do not ask for `IsRealVec`; they apply to a real field as a special case.
- `div(ℛ f) = f` for mean-zero divergence-free `f`, on coefficients and on the evaluated fields.
- The torus convention: phase `e^{2π i ξ·x}`, period `1`, stated by `eval_periodic` and `evalV_periodic`.

The pointwise statement “the evaluated matrix has real entries” is `IsRealMat` plus `conj_eval` on each `entryPolyMat`. It is not named.

The convention mismatch with CI1 is real. CI1’s `mode` is `c e^{i k·x}`. `pderiv_mode` multiplies by `i k_j`. `mode_periodic` and `periodic_field` shift by `2π m`. The header of `InverseDivergence.lean` says that multiplication by `2π i ξ` is as in CI1. CI1 multiplies by `i k`.

The same function on the two tori is the change of coordinate `y = x/(2π)`. Then `e^{i ξ·x} = e^{2π i ξ·y}`, so the integer frequency is the same vector, and `∂/∂x_j = (1/(2π)) ∂/∂y_j`. CI5’s `ℛ` inverts the `y`-divergence. The `x`-divergence is smaller by `2π`, so the matrix that satisfies `div_x R = f` is `2π` times CI5’s `ℛ` on the same coefficients. The Frobenius bound in CI1’s coordinates is therefore

`‖R‖_F ≤ 2 ‖f‖_{ℓ¹} / μ`

in general, and `√2 ‖f‖_{ℓ¹} / μ` when `f` is divergence-free. Both are still `O(1/λ)` when `μ` is the frequency `λ|k|` of `e^{i λ k·x}`. Quoting `1/(π μ)` on a CI1 wave understates the corrector by `2π`.

CI5 uses the same period-`1` phase as CI2 (`e^{2π i n·x}` on `AddCircle 1`). CI7’s blueprint writes the CI1 exponent `e^{i λ k_j·x}` and takes the `ℛ` term from CI5. Nothing in this file rescales `x ↦ x/(2π)`.

`divTensor` in `Beltrami.lean` is `∑_j ∂_j A_{ij}`, the second index. `divMat` here is `∑_i ∂_i R_{ij}`, the first index. `ℛ f` is symmetric, and on a symmetric matrix the two contractions are the same vector.

## Assumptions

The statements were checked by expansion and by the numeric residuals above. The Lean proofs were read and not re-elaborated, so a proof that fails to compile would not show up here. The blueprint’s second-pass record says the listed theorems print `propext`, `Classical.choice`, `Quot.sound` only. `supportFinset` uses `Classical.choose`; choice is expected. This pass did not regenerate `#print axioms`.

`f̂(0) = 0` is not identified with an integral. `evalMat` of an `IsRealMat` field is not a named lemma. The operator-norm bound on a divergence-free coefficient is larger than the eigenvalue `|v|/(2π|ξ|)` by a factor of two.
