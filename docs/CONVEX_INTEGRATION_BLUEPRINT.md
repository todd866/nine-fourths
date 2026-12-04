# Convex integration in Lean: blueprint

Goal: formalise the mechanism by which 3D Euler admits continuous or Hölder weak solutions that do not conserve energy. This is the dissipative half of Onsager's threshold. The energy-conserving half is `Unification/OnsagerFlux.lean`.

Bridges:
- De Lellis, C. and Székelyhidi, L. Jr. (2013), "Dissipative continuous Euler flows", Invent. Math. 193, 377–407, doi 10.1007/s00222-012-0429-9. This is the scheme followed here.
- Isett, P., arXiv:1608.08301 (the full threshold 1/3).
- Buckmaster, De Lellis, Székelyhidi and Vicol, arXiv:1701.08678.
- Bruè and De Lellis, arXiv:2207.06301 (forced Navier–Stokes).

Dimension belongs to the record domain. The torus T³ is a record domain of dimension 3. Where a lemma holds for any d, state it for d.

Modules live under `lean/mathlib/Unification/ConvexIntegration/`. Each is a separate worker job. Interfaces are given below; a worker may sharpen a statement, but must report any change of meaning.

Wave 1 (independent):
- **CI1 `Beltrami.lean`.** Finite Fourier sums on T³ over a `Finset` of nonzero integer vectors k with |k| = λ. For each k, pick complex vectors B_k with k·B_k = 0, i k×B_k = λ B_k, and B_{−k} = conj B_k. Then W(x) = Σ a_k B_k e^{ik·x}, with a_{−k} = conj a_k, is real, divergence-free and Beltrami (curl W = λW). It is a stationary Euler solution: div(W⊗W) = ∇(|W|²/2). Derivatives act on finite sums formally (multiplication by ik), which is enough.
- **CI2 `BeltramiAverage.lean`.** The spatial average satisfies ⟨W⊗W⟩ = Σ_k (|a_k|²/2)(Id − k⊗k/|k|²) when the frequency set has no resonant pairs other than k, −k (the De Lellis–Székelyhidi Lemma 3.2 setting).
- **CI3 `GeometricLemma.lean`.** There are finitely many integer directions k_1,…,k_m and continuous (ideally smooth) functions γ_j ≥ 0 on a neighbourhood N of Id in the symmetric 3×3 matrices, with R = Σ_j γ_j(R)² (Id − k_j⊗k_j/|k_j|²) for all R ∈ N (De Lellis–Székelyhidi Lemma 3.3). Route: the six matrices Id − k⊗k/|k|² for a suitable set of six k span Sym(3), and Id has strictly positive coefficients; the coefficients depend linearly on R, so positivity persists on a neighbourhood. Finite-dimensional linear algebra.
- **CI4 `Mollify.lean`.** On ℝ^d with a standard mollifier φ_ℓ:
  - ‖f − f*φ_ℓ‖_∞ ≤ C ℓ^α [f]_α;
  - the commutator estimate ‖(fg)*φ_ℓ − (f*φ_ℓ)(g*φ_ℓ)‖_∞ ≤ C ℓ^{2α} [f]_α [g]_α (Constantin–E–Titi 1994).
  Use Mathlib's `convolution` and `HolderWith`. Periodic versions are optional.
- **CI5 `InverseDivergence.lean`.** On trigonometric polynomials on T^d, the Fourier multiplier ℛ takes mean-zero vector fields to symmetric matrix fields with div ℛ f = f + ∇(Δ⁻¹ div f). If f is also divergence-free, ℛ f is traceless and div ℛ f = f. For f supported at frequencies |ξ| ≥ λ > 0, the ℓ¹-of-coefficients estimate gives ‖ℛ f‖ ≤ C ‖f‖/λ.
- **CI6 `EulerReynolds.lean`.** Encode `∂_t v + div(v⊗v) + ∇p = div R` and weak incompressibility on `T^d × [0,T]`. The momentum test pairs `∂_t φ` with `v`, `∇φ` with `v⊗v − R`, and `div φ` with `+p`. The limit theorem uses uniform velocity convergence and integrable pressure differences tending to zero in `L¹` on the cylinder, globally measurable velocity and pressure limits, and global uniform stress decay.

Wave 2 (after wave 1 merges):
- **CI7 `OneStep.lean`.** With frozen coefficients for symmetric `R ∈ nbhd`, the twelve-wave perturbation of frequency magnitude `λ = |N| √2` for `N ≠ 0` has ⟨w⊗w⟩ = R by CI1–CI3. For each row f of the oscillatory remainder, CI5 gives a symmetric matrix field ℛ f with div ℛ f = f + ∇(Δ⁻¹ div f) and an ℓ¹-of-coefficients bound of order 1/λ.
- **CI8 `Iteration.lean`.** The inductive proposition of De Lellis–Székelyhidi (2013), stated with its estimates as hypotheses. The scheme converges to a continuous weak solution whose energy follows a prescribed profile e(t). A non-constant e gives non-conservation. Heavy analytic estimates may enter as named inputs here, provided each is stated precisely with its source.

Rules for every module:
- no `sorry`, `admit`, `axiom` or `native_decide`;
- `#print axioms` coverage;
- no hollow theorems;
- named inputs only where the blueprint allows, each stated precisely with its source.

## Recorded results

- **CI5 `InverseDivergence.lean`** (namespace `Unification.ConvexIntegration.InverseDivergence`, any dimension `d`). A trigonometric polynomial is its finitely supported coefficient family on `ℤ^d` (`Trig`); derivatives act on coefficients as multiplication by `2πi ξ` (`deriv`, `divVec`, `divMat`, `gradVec`). `inverseDivergence` has the matrix symbol `-i (ξ ⊗ v + v ⊗ ξ) / (2π |ξ|²)`. Proved, for every `d`:
  - `inverseDivergence_transpose`: `ℛ f` is symmetric;
  - `inverseDivergence_traceless`: `ℛ f` is traceless when `f` is divergence-free;
  - `div_inverseDivergence`: for mean-zero `f`, `div (ℛ f) = f + ∇ (Δ⁻¹ (div f))` exactly;
  - `div_inverseDivergence_eq`: for mean-zero, divergence-free `f`, `div (ℛ f) = f`;
  - `inverseDivergence_l1_estimate`: if every frequency of `f` has `|ξ| ≥ μ > 0`, then the sum over `ξ` of the Frobenius norms of the coefficients of `ℛ f` is at most `‖f‖_{ℓ¹} / (π μ)`;
  - `eval_periodic`, `hasDerivAt_eval_line`: the evaluated polynomial is `ℤ^d`-periodic and the formal derivative `deriv i f` is its partial derivative along the `i`-th coordinate lines.

  Real-valued fields, operator-norm estimates, and bounds on the size of the evaluated field remain outside these results. The coefficient estimate uses the Frobenius norm with constant `1/π`.

## CI5 second pass (`.worktrees/ci5a`)

Same module and namespace, on top of the record above; every earlier name keeps its statement.
All in any dimension `d`; all listed theorems print only `propext`, `Classical.choice`,
`Quot.sound`.

- **Size of the evaluated field.** `evalV` evaluates a `V`-valued polynomial, `evalVec` and
  `evalMat` the vector and matrix fields. `norm_eval_le`, `norm_evalVec_le`: `|f(x)| ≤ ‖f‖_{ℓ¹}`.
  `frob_evalMat_le`: `‖R(x)‖_F ≤ Σ_ξ ‖R̂(ξ)‖_F`. Hence `frob_evalMat_inverseDivergence_le`: if
  every frequency of `f` has `|ξ| ≥ μ > 0`, then for every `x`, `‖(ℛ f)(x)‖_F ≤ ‖f‖_{ℓ¹}/(πμ)`.
  This closes the "no statement about the evaluated function's size" gap.
- **Real-valued fields.** `IsReal f` is `f̂(-ξ) = conj f̂(ξ)` (and `IsRealVec`, `IsRealMat`).
  `inverseDivergence_real`: `ℛ` maps real vector fields to real matrix fields. `divVec_real`,
  `conj_eval`: the divergence of a real field is real, and the evaluation of a real field is real.
- **Exact size of the symbol.** `frob_symGradCoeff_sq`: for `ξ ≠ 0`,
  `|ℛ̂(ξ) v|_F² = (|ξ|² |v|² + |ξ · v|²)/(2π² |ξ|⁴)`. Consequences:
  `inverseDivergence_l1_estimate_divfree` improves the constant to `1/(√2 π μ)` when
  `ξ · f̂(ξ) = 0` for every `ξ` (`divVec_eq_zero_iff` shows this is `div f = 0`), and
  `frob_symGradCoeff_parallel` shows `1/π` is attained, so the general constant is sharp.
- **Operator norm.** `norm_symGradCoeff_mulVec`, `opNorm_symGradCoeff`: `‖ℛ̂(ξ) v‖_{op} ≤ |v|/(π|ξ|)`.
- **The identity holds for functions, not only coefficients.** `hasDerivAt_evalV_line` (any
  complex normed space `V`) and `hasDerivAt_evalVec_line`: the formal derivative is the partial
  derivative of the evaluated field. `hasDerivAt_div_evalMat`: the divergence of the evaluated
  matrix field, `∑_i ∂_i u_i(x)` component by component, is the evaluation of `divMat`.
  `evalVec_div_inverseDivergence`: `div (ℛ f)(x) = f(x)` for mean-zero, divergence-free `f`.

Still open after both passes: the mean-zero hypothesis on `f 0 = 0` is stated on the coefficient
at the zero frequency, not as an integral; nothing is said about the torus `ℝ^d/ℤ^d` as a manifold
(evaluation lives on `ℝ^d` and is `ℤ^d`-periodic); no `L^∞`-in-time or space-time statement, which
belongs to CI7.

## CI4 record

`Unification.ConvexIntegration.Mollify` proves the two uniform estimates on Euclidean `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`, Lebesgue measure). The kernel is nonnegative, continuous, compactly
supported and of integral one; smoothness is not used. The Hölder exponent satisfies `0 < α`,
so a Hölder function is continuous and the convolution exists. `[f]_α` is `nnHolderNorm`.

- `mollify_holder_sup_le`: `‖f − f ∗ φ_ℓ‖_∞ ≤ (∫ φ(y) ‖y‖^α dy) ℓ^α [f]_α`.
- `mollify_commutator_sup_le`: the Constantin–E–Titi commutator is at most
  `(∫ φ ‖y‖^{2α} dy + (∫ φ ‖y‖^α dy)^2) ℓ^{2α} [f]_α [g]_α`.

Periodic mollifiers are left optional, as in the blueprint.

## Record: what each module proved

### CI1 `Beltrami.lean` (wave 1, branch `ci1`)

Namespace `ConvexIntegration.Beltrami`, file `lean/mathlib/Unification/ConvexIntegration/Beltrami.lean`.
No `sorry`, no named inputs; every theorem rests on `propext`, `Classical.choice`, `Quot.sound` only.

- Data: `FourierModes d` (finite symmetric frequency set `K ⊆ ℤ^d \ {0}`, amplitudes `B_k` with
  `k·B_k = 0`, Hermitian symmetry of `a` and `B`) and `BeltramiModes` (dimension 3, plus
  `∑ k_i² = λ²` and `i k × B_k = λ B_k`).
- Proved, in every dimension `d`: the field is `C^n` for all `n` (`contDiff_field`), real
  (`ofReal_field`: the complex sum is the complexification of `W`), periodic with every
  period `2π m`, `m ∈ ℤ^d` (`periodic_field`), divergence-free (`divergence_field_eq_zero`).
- Proved in dimension 3: `curl W = λ W` (`curl_field`) and `div (W ⊗ W) = ∇(|W|²/2)`
  (`beltrami_field_stationary_euler`), the latter through a general lemma
  (`divTensor_sq_eq_grad`) for any `C¹` field with `curl W = λ W` and `div W = 0`.
- Non-vacuity: `BeltramiModes.ofWave` builds the data from one wave and its conjugate;
  `axial` is a concrete instance whose field does not vanish (`axial_field_ne_zero`).
- Build: `lake build Unification.ConvexIntegration.Beltrami` exit 0, no
  warnings; all eleven `#print axioms` lines report `[propext, Classical.choice, Quot.sound]`.
  Not yet imported from `Unification.lean` (the lead adds the import at merge).

Changes of surface, none of meaning: `T³` is realised as periodic fields on `ℝ³` (the
identities hold pointwise on `ℝ³`, so on the torus; no quotient manifold structure is used).
With the blueprint's literal exponent `e^{i k·x}` for integer `k`, the waves are periodic with
periods `2π m`, `m ∈ ℤ³`, not `m`: the torus is `(ℝ/2πℤ)³`, not `(ℝ/ℤ)³`. Downstream modules
evaluate the CI1 mode at `2πx` for unit-torus coordinate `x`.
Derivatives are coordinate partial derivatives defined as directional derivatives (`pderiv`);
`divergence`, `curl`, `grad` and `divTensor` are defined in this file, because the pinned
Mathlib has no such definitions. Other modules that need these operators should import them
from here rather than redefine them. `k·B_k = 0` is kept as a hypothesis of the data, although
`dotProduct_eq_zero_of_beltrami` shows it follows from `i k × B_k = λ B_k` when `λ ≠ 0`.

## Record: CI2 `BeltramiAverage.lean` (proved, 2026-12-04)

Module `lean/mathlib/Unification/ConvexIntegration/BeltramiAverage.lean`, namespace
`Unification.ConvexIntegration.BeltramiAverage`. The torus is `Torus d = Fin d → AddCircle (1 : ℝ)`
and the average is the integral for `volume`, the normalised Haar measure (total mass `1`).

- `integral_wave`: the characters of `𝕋^d` are orthogonal (any `d`).
- `average_outer`: for a trigonometric sum `W` whose wave vectors are pairwise distinct on the
  frequency set, `⟨W_i conj W_j⟩ = ∑_k |a_k|² B_{k,i} conj B_{k,j}` (any `d`).
- `trigVec_real`: under the pairing `k ↦ -k` (amplitudes and polarisations conjugate) `W` is
  real-valued.
- `beltrami_polarization`: `v · B = 0` and `i (v × B) = s B` with `s² = |v|² ≠ 0` give
  `Re(B_i conj B_j) = (|B|²/2)(δ_ij − v_i v_j/|v|²)`.
- `beltrami_average`, `beltrami_average_unit`, `beltrami_average_matrix`: the blueprint statement
  `⟨W ⊗ W⟩ = ∑_k (|a_k|²/2)(Id − k ⊗ k/|k|²)`, entrywise and as `3×3` matrices.

Changes of meaning against the CI2 text above:
- "no resonant pairs other than `k, −k`" is stated as injectivity of the wave-vector map on the
  frequency set (`hinj`), which is what the proof uses on the torus.
- The factor `1/2` comes from the Beltrami condition, so the blueprint's exact form needs unit
  polarisations: hypothesis `hunit : ∑_l |B_{k,l}|² = 1`. `beltrami_average` is the form without
  that hypothesis.
- `|a_k|²` is written `‖a_k‖ * ‖a_k‖`.
- Each wave vector needs `|ν_k| ≠ 0` (`hBel`), which is implied by a nonzero Beltrami vector.

Axioms (`#print axioms`): propext, Classical.choice, Quot.sound only.

## Status: CI3 `GeometricLemma.lean` (2026-12-04, branch `ci3a`)

Proved, no named inputs, no change of meaning (the statement is for symmetric `R`, as the blueprint says).

- Directions `k_j = (1,1,0), (1,0,1), (0,1,1), (1,-1,0), (1,0,-1), (0,1,-1)`. `pinv k = Id − k⊗k/|k|²` is, for any `k ≠ 0` in any finite dimension, symmetric, idempotent, positive semidefinite, trace `d − 1`, with kernel `ℝk`.
- `coord j R` are explicit linear coordinates (`coord j Id = 1/4`) with `R = ∑_j coord j R • pinv k_j` for every symmetric `R` (`sum_coord_smul_pinv`). They are unique (`coord_eq_of_eq_sum_smul_pinv`), so the six projectors are linearly independent (`smul_pinv_eq_zero_iff`).
- `gamma j R = √(coord j R)`. `geometric_lemma_of_nonneg`: every symmetric `R` with `coord j R ≥ 0` for all `j` satisfies `R = ∑_j γ_j(R)² • pinv k_j`, `γ_j ≥ 0`.
- `nbhd = {R | ∀ j, 0 < coord j R}` is open, contains `Id` and every `R` whose entries are within `1/16` of `Id`. `geometric_lemma` is the statement on `nbhd`; `γ_j` is continuous everywhere and smooth on `nbhd` (`continuous_gamma`, `contDiffOn_gamma`).

## CI6 record

`Unification.ConvexIntegration.EulerReynolds`, for every dimension `d`, on the cylinder
`T^d × [0, T]` with `T^d = (ℝ/ℤ)^d` and Lebesgue measure. The entry `dx (x,t) i j`
is `∂ᵢφⱼ(x,t)`, obtained by differentiating `s ↦ φⱼ(x + s e_i,t)` at `s = 0`.
Thus `R : ∇φ = ∑ᵢⱼ Rᵢⱼ ∂ᵢφⱼ` and `(div R)ⱼ = ∑ᵢ ∂ᵢRᵢⱼ`, the first-index
contraction also used in `InverseDivergence.divMat`.

- `TestFun`: a vector test function `φ : T^d × ℝ → ℝ^d`, differentiable in time and
  along every coordinate circle, with bounded measurable `dt` and `dx`, vanishing outside
  `(0, T)` in time.
- `ScalarTestFun`: a scalar test function `ψ : T^d × ℝ → ℝ`, differentiable along every
  coordinate circle, with bounded measurable `df`. No support condition.
- `WeakEulerReynolds v p R`: `v`, `p`, `R` integrable on the cylinder;
  `∫ (v · ∂_t φ + (v ⊗ v) : ∇φ + p div φ − R : ∇φ) = 0` for every `φ : TestFun`; and
  `∫ ∑_i v_i ∂_i ψ = 0` for every `ψ : ScalarTestFun` (weak incompressibility).
- `WeakEulerSolution v p := WeakEulerReynolds v p 0`.
- `eulerReynolds_limit` gives a weak Euler solution `(v, p)` from weak Euler–Reynolds
  solutions `(v q, p q, R q)`. The hypotheses require globally measurable `v` and `p`,
  uniform velocity convergence on the cylinder, and integrable `|p q − p|` on the cylinder
  with integrals tending to zero. Stress converges uniformly to zero on all of `T^d × ℝ`.
  Uniform velocity convergence also passes weak incompressibility to the limit.

Changes against the first version (commit `4e61748`), both definition bugs:

1. **`dx` was evaluated at the wrong point.** `TestFun.dx_deriv` required the derivative of
   `s ↦ f (x + s e_j, t) i` at `s = t`, so `dx (x, t) i j` was the derivative at the shifted
   point `x + t e_j`, not ∂_j f_i at `(x, t)`, and the weak form was not Euler's. The field now
   requires `DifferentiableAt … 0` and `deriv (…) 0 = dx (x, t) i`; docstrings say "at `s = 0`".
2. **Incompressibility was missing.** `WeakEulerReynolds` had only the Euler–Reynolds relation,
   so any integrable field solved it with a large enough `R`. The new field `div_free` states
   `∫ ∑_i v_i ∂_i ψ = 0` over the cylinder for every `ScalarTestFun`, and `eulerReynolds_limit`
   proves it for the limit field.

The exhibited solution is the zero triple. The two test witnesses have nonzero derivatives.

- `weakEulerReynolds_zero`: `v = 0`, `p = 0`, `R = 0` is a weak Euler–Reynolds solution
  (both integrals vanish identically).
- `exists_testFun_time`: for `0 < T`, a test function constant in space, `φ(x, t) = e_{i₀} χ(t)`
  with `χ(t) = t² (T − t)²` on `[0, T]` and `0` outside, nonzero at time `T/2` with nonzero time derivative at `T/4`.
- `exists_testFun_space`: for `0 < T` and any indices `i₀, j₀`, a genuinely spatially varying
  test function `φ(x, t) k = (e_{i₀})_k χ(t) cos(2π x_{j₀})`. It is nonzero in component `i₀`
  at `(0, T/2)`, and `dx (x, T/2) j₀ i₀` (the `j₀`-th partial derivative of component `i₀`) is
  `−2π χ(T/2)` at `x_{j₀} = 1/4`, which is nonzero. This one shows the corrected convention
  for `dx` at work: `dx … j₀ i₀` is the derivative at `x` itself, of a function that really
  varies in space.

No symmetry or tracelessness of `R` is assumed or used.

Third correction, found while compiling (the uncompiled draft asserted something false):
the draft `exists_testFun_space` claimed `dx (x, T/2) i₀ j₀ ≠ 0`. In `dx z i k` the first
index is the direction and the second the component, so that is the `i₀`-th derivative of
component `j₀`, and component `j₀` of the function is identically `0` when `j₀ ≠ i₀`. The
statement is now `dx (x, T/2) j₀ i₀ ≠ 0`. Along the same way `testFunOfProfileCircle` gained
the hypothesis `Measurable χ` (the profile itself, not only its derivative, enters `dx`).

Verification of the earlier revision (4 Dec 2026, Lean 4.34.1, also checked by the umbrella build):
`lake build Unification.ConvexIntegration.EulerReynolds` ends
`Build completed successfully (3579 jobs)`. Seven linter warnings remain, none new in the
fixes (six unused binder names in the size lemmas and `integral_pair_integrable`, one
`simpa` that could be `simp`).

`#print axioms` on `eulerReynolds_limit`, `weakEulerReynolds_zero`, `exists_testFun_time` and `exists_testFun_space` lists only `propext`, `Classical.choice` and `Quot.sound`.

## CI7 record `OneStep.lean` (2026-12-04, branches `ci7`, `ci72`, `ci73`)

Module `lean/mathlib/Unification/ConvexIntegration/OneStep.lean`, namespace
`Unification.ConvexIntegration.OneStep`. No `sorry`, no named inputs.

**Status: proved and compiled (4 December 2026, Lean 4.34.1).**
`lake build Unification.ConvexIntegration.OneStep` succeeds, and the module is also checked
in the full `lake build Unification`. All 38 `#print axioms` lines in the module list only
`propext`, `Classical.choice` and `Quot.sound`.

Setup. `N` is a nonzero integer. `stepModes R hN`, `average_step` and the CI5 estimate take
`hN : N ≠ 0`; `remainder_freq_lower` needs no hypothesis on `N`. The frequency magnitude
is `λ = |N| √2` (`lamN`); the CI1 data `stepModes` inside carries the signed `N √2`, which
fixes the sign in `i (ν × B) = λ B`. The twelve waves are indexed
by `Idx = Fin 6 × Fin 2` (a direction and a sign), with wave vectors `nu N (j, 0) = N k_j`,
`nu N (j, 1) = −N k_j` for the six directions `k_j = dir j` of CI3. The polarisation
`pol j = ½ (k_j × e_j) − (i/√2) e_j`, with `e_j` the coordinate axis at the zero entry of `k_j`,
is a unit Beltrami vector (`pol_orth`, `pol_beltrami`: `i (k_j × B) = √2 B`, `pol_unit`); the
negative wave carries the conjugate. The frozen amplitude is `γ_j (R)`. `stepModes R hN` is
CI1's `BeltramiModes` with `lam = N √2`, and `stepField R hN` is its real field on `ℝ³`,
periodic with every period in `ℤ³`.

Proved:

1. `average_step`, `average_step_matrix`: the spatial average of `w ⊗ w` is `R` **exactly**, with
   no factor (`⟨w_i w_j⟩ = R i j`) for symmetric `R ∈ nbhd`. Reason: each of the two waves
   `± N k_j` contributes `(γ_j²/2) proj` in `beltrami_average_unit`, and `proj` ignores the
   scaling and the sign of its argument (`proj_smul`). The proof is `beltrami_average_unit` (CI2)
   followed by `geometric_lemma` (CI3); `coef_zero` is the same statement for the
   zero-frequency coefficient.
2. `divergence_stepField_eq_zero`: `w` is divergence-free, from CI1's
   `divergence_field_eq_zero` through `divergence_scale`.
3. `trig_expand`: `w_i w_j` is the trigonometric sum of `coef R N ξ i j` over `freqSet N`, the
   finite set of sums `ν_p + ν_q`. For symmetric `R ∈ nbhd`, `remainder_pointwise` expresses
   `w_i w_j − R i j` as the trigonometric sum of `remainder R N` over `freqSet N`. Its
   support lies in `posSet N`, the set of nonzero candidate sums `N (± k_a ± k_b)`.
   `remainder_freq_lower` gives `|ξ| ≥ λ = |N| √2` for every candidate and every `N`.
4. `inverseDivergence_remainder`: CI5's `inverseDivergence_l1_estimate` at `μ = λ` gives, for
   each row `i`, `l1Frob (ℛ (rowPoly R N i)) ≤ C (R) / (π λ)` with `C (R) = (2 ∑_j γ_j (R))²`
   (`CStep`). `inverseDivergence_remainder_total` sums the three rows: `3 C (R) / (π λ)`. The
   constant comes from `l1_rowPoly_le`: the `ℓ¹` norm of a row is at most
   `(∑_{p} γ_{p.1})² = (2 ∑_j γ_j)²`, each pair of unit waves contributing `γ_p γ_q`.
   `div_inverseDivergence_remainder`, `remainder_inverseDivergence_symm`: the CI5 identities
   on these rows.

Non-resonance, all decided on the six directions (`decide` in the kernel):

- `nu_inj`: for `N ≠ 0` the twelve wave vectors are pairwise distinct. This is CI2's `hinj`.
- `dir_eq_iff`, `dir_add_ne_zero`: the six directions are pairwise distinct and no two of them
  cancel. **No statement of distinct sums is made**: sums of two directions do coincide
  (`dir_sum_coincidence`: `k₀ + k₃ = k₁ + k₄ = (2,0,0)`, also `k₁ + k₅ = k₂ + k₄ = (1,1,0)`),
  see the last bullet of "Changes against the blueprint text".
- `dir_norm_sq_add`, `dir_norm_sq_sub`, `du_norm_sq` (through `du_pos_pos`, `du_pos_neg`,
  `du_neg_pos`, `du_neg_neg`): every nonzero sum of two signed directions has squared length at
  least `2`.
- `sumNu_eq_zero_iff`: a wave cancels only against its own conjugate.
- `sumNu_norm_sq`, `nu_norm_sq`: every nonzero sum of two signed directions has squared length
  at least `2 N² = λ²`, and every wave vector has squared length `2 N²`.

Instance `R = Id` (not hollow): `gamma_one` (`γ_j (Id) = 1/2`), `sum_gamma_one`
(`∑_j γ_j (Id) = 3`), `average_step_one` (the average is the identity),
`CStep_one` (`C (Id) = (2 · 3)² = 36`), `inverseDivergence_remainder_one` (`36 / (π λ)` per
row), `inverseDivergence_remainder_one_total` (`108 / (π λ)` over the three rows, any
`N ≠ 0`), `inverseDivergence_remainder_one_total_one` (`108 / (π √2)` at `N = 1`),
`step_one_ne_zero` (the step is not the zero field).

Changes against the blueprint text, all of surface:

- The original blueprint wrote `γ_j(R) B_{k_j} e^{iλ k_j·x}`. CI1's exponent needs an integer wave
  vector, and CI3's `k_j` have length `√2`, so the frequency magnitude is `λ = |N| √2` for a
  nonzero integer `N`.
- **Frequency magnitude.** The uncompiled draft used `N √2`. For `N < 0`, the resulting
  inequality `N √2 ≤ ‖ξ‖` holds trivially by nonnegativity of the norm and supplies no
  positive cutoff for the CI5 estimate. Using `λ = |N| √2` gives a positive cutoff for every
  `N ≠ 0`. The lower bound `remainder_freq_lower` holds for all integers `N`.
- The torus: CI1 is on `(ℝ/2πℤ)³`, CI2 and CI5 on `(ℝ/ℤ)³`. The bridge is the scaling
  `x ↦ 2πx`: `mode_eq_wave` (CI1's plane wave is CI2's wave), `pderiv_scale`,
  `divergence_scale`. The average is CI2's integral over `Torus 3` for the normalised Haar
  measure (`stepField_cfield` identifies `w` with CI2's trigonometric sum on the torus); it is
  not stated as an integral over a cube in `ℝ³`.
- **"No `k_i + k_j` coincidences" is false for CI3's six directions, even with both signs
  positive**: `k₀ + k₃ = k₁ + k₄ = (2,0,0)` (`dir_sum_coincidence`) and
  `k₁ + k₅ = k₂ + k₄ = (1,1,0)`; with mixed signs, `− k₂ − k₅ = k₃ − k₀ = (0,−2,0)`
  (`mixed_sign_coincidence`). Since every wave has the common frequency `λ`, these
  coincidences are present in the original ansatz `γ_j(R) B_{k_j} e^{iλ k_j·x}`; no choice of
  `λ` removes them. They are not needed: CI2's `hinj` is pairwise distinctness of the twelve
  wave vectors (`nu_inj`), and the estimate of CI7 (3) sums the `ℓ¹` norm over all ordered
  pairs of waves, so coinciding sums only combine coefficients. What the non-resonance has to
  and does give is the lower bound: every nonzero `± N k_a ± N k_b` has `|ξ| ≥ λ`.
- CI5's `ℛ` acts on each row `f = rowPoly R N i` of the remainder, producing three symmetric
  matrix fields. Each satisfies `div ℛ f = f + ∇ (Δ⁻¹ div f)` by
  `div_inverseDivergence_remainder`. The Beltrami identity `div (W ⊗ W) = ∇ (|W|²/2)` is
  proved by De Lellis and Székelyhidi. [Proposition 3.1](https://arxiv.org/pdf/1202.1751)
- As in CI5, the estimate is on Fourier coefficients (`ℓ¹` of Frobenius norms, constant
  `1/π`), with no statement about the size of the evaluated field.
- **The constant for `R = Id` is `36` per row, not `9`.** The uncompiled draft and its record
  said `C (Id) = 9` and `27` in total. That is an arithmetic error: `γ_j (Id) = 1/2` for six
  directions, so `∑_j γ_j = 3` and `C (Id) = (2 · 3)² = 36`. The compiler caught it: in build 6
  the proof of `CStep_one : CStep 1 = 9` left the goal `False` (log: `1238:64: unsolved
  goals ⊢ False`). The theorems now state 36 and 108.
- The constant is not sharp. `C (R) = (∑_p γ_{p.1} (R))²` counts all ordered pairs of the
  twelve waves, including the twelve pairs `q = flip p`, whose sum is the zero frequency and
  which the remainder drops. For `R = Id` the row bound `l1_rowPoly_le` could therefore be
  `36 − 12 · (1/2)² = 33`; the proved bound is the coarser 36. Sharpening it was not attempted.
- Names added or changed against the `ci72` draft while compiling: `fin2` (a `Fin 2` case split;
  `Fin.eq_zero_or_eq_one` does not exist in the pinned Mathlib), `sum_sq_smul_dir`, `toC2_eq_toC1`,
  `re_mul_conj`, `norm_toLp_smul_fun` (`‖c • u‖` entrywise through `toLp`), `sum_gamma_one`,
  `inverseDivergence_remainder_one_total_one`; `inverseDivergence_remainder_one_total` now
  states `108 / (π λ)` for every `N ≠ 0`. The earlier draft also called a lemma `pos_sum_eq`;
  it was never defined, is false (sums coincide, see above) and is not needed.

Not done: the Euler–Reynolds identity with a velocity field (time dependence,
`div (w ⊗ w − R)` as a gradient), the sharp constant above, and the operator norm. A CI6
commit (`EulerReynolds.lean`) reached `origin/main` while this job ran; this branch is based on
the earlier `ci72` commit and neither contains nor imports it.
