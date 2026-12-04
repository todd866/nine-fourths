# Hollowness and correctness review, 4 Dec 2026

Read-only pass over the Lean named in the task. No `lake` build and no `verify.sh`, as requested. No `sorry`, `admit`, or `native_decide` appears in these files (the only `axiom` hits are `#print axioms` lines). A second model was not called: the task forbids external services.

Each verdict is about the formal statement. A docstring defect is recorded under the module and does not by itself make the theorem hollow. "Hollow" would mean an unsatisfiable hypothesis, a hypothesis that already is the conclusion, or a definition that forces the claim (a flux that is zero as a definition, a Besov bound that forces the zero field).

`BRIDGES.md` and `CONVEX_INTEGRATION_BLUEPRINT.md` are the comparison texts. `PlanarNoStretching.lean` is in neither.

## `Unification/OnsagerFlux.lean` — SOUND

Main statements: `energyFlux`, `energyFluxInf`, `HasBesovShellDecay`, `HasBesovShellDecayInf`, `energyFlux_abs_le_localized_shells`, `energyFlux_abs_le_besov`, `uniform_energyFlux_tendsto_zero_of_besov`, `no_uniform_flux_anomaly_of_besov`, `energyFluxInf_abs_le_besov`, `energyFluxInf_tendsto_zero_of_besov`, `no_flux_anomaly_inf_of_besov`, `energyFlux_eq_zero_above_grain`, `energyFlux_eq_zero_above_two_mul_grain`, `energyFluxInf_eq_zero_above_two_mul_grain`, `exists_nontrivial_besov_field`.

`energyFlux T K u` is `(triForm T u u (lowPass T K u)).re`. It becomes zero when the low-pass is the field itself, which is what `energyFlux_eq_zero_above_grain` proves for a finite grain `K₀` and every cutoff `K ≥ K₀ > 0`. Below the grain the low-pass is a proper cutoff, so the same definition is the triad commutator `energyFlux_eq_symm_triad_sum`. The constant `416` in `energyFlux_abs_le_localized_shells` is derived in the file as `6 * (208 / 3)`.

`HasBesovShellDecay` does not force the zero field. `exists_nontrivial_besov_field` builds, on a 3-dimensional truncation with modes `±(1,0,0)`, the real divergence-free field with both modes equal to `(0,1,0)`, and a positive `M`, for every real `α` (the docstring says `α > 0`; the statement has no sign hypothesis). Any finitely supported field obeys the same bound for large enough `M`, because `A_n` vanishes past the last occupied shell. On one finite truncation the limit `Π_K → 0` is then the grain cutoff. The content of the Besov theorems is the rate `|Π_K| ≤ besovFluxConst α * M^3 * K^(1 - 3α)` for `0 < α < 1`, and the uniform and `ℓ²` statements: a family with one pair `(M, α)`, `α > 1/3`, cannot keep a flux floor (`no_uniform_flux_anomaly_of_besov`), and a square-summable field with `HasBesovShellDecayInf` has `energyFluxInf K u → 0` (`energyFluxInf_tendsto_zero_of_besov`). For `α ≥ 1` the proof clamps the exponent to `min(α, 2/3)` through `HasBesovShellDecay.mono_exp`, which is valid because `K_n ≥ 1`.

`energyFluxInf` is an absolutely convergent triad sum when `IsSquareSummable` holds (`summable_modeFluxPair`). The vanishing theorems assume that hypothesis.

The module header calls this the energy-conserving half in Fourier / shell-flux form, and the enumerated claims match the theorems: `Π_K → 0` under Fourier `ℓ^{3/2}` shell decay. They do not state weak-solution energy conservation. `shellAmp`'s docstring calls `A_n` the Hausdorff–Young partner of the shell `L³` norm; that identification is not a theorem in the file.

`BRIDGES.md`, the Onsager row, lists the same declarations and says the passage from a weak Euler solution in `B^α_{3,∞}` to time-integrated energy conservation needs Littlewood–Paley `L³` Bernstein estimates and mollifier commutators, which are not in Mathlib. That matches the Lean. The same row also names `energyFlux_eq_zero_above_two_mul_grain`, which is the finite-grain cutoff `K > 2K₀`, true for every regularity. It sits in the `α > 1/3` row as an extra listed lemma, and the "what a derivation needs" cell does not treat it as the threshold.

The constant `416` is not checked here against Cheskidov–Constantin–Friedlander–Shvydkoy 2008, equation 20. The file proves the inequality it states.

## `Unification/ConvexIntegration/Beltrami.lean` — SOUND

Namespace `ConvexIntegration.Beltrami`. Main statements: `ofReal_field`, `periodic_field`, `contDiff_field`, `divergence_field_eq_zero`, `curl_field`, `divTensor_sq_eq_grad`, `beltrami_field_stationary_euler`, `BeltramiModes.ofWave`, `axial`, `axial_field_ne_zero`.

`BeltramiModes` asks for one `λ` with `|k|² = λ²` and `i k × B_k = λ B_k` on a finite set closed under `k ↦ -k`. `curl_field` is `curl W = λ W`. `beltrami_field_stationary_euler` is `div(W ⊗ W) = ∇(|W|²/2)`, obtained from `divTensor_sq_eq_grad` for any `C¹` field with that curl and zero divergence. The cross-product identities in `divTensor_sq_eq_grad` are the standard cancellation `W × (λ W) = 0`.

The data are inhabited. `axial` is `BeltramiModes.ofWave` at frequency `(0,0,1)`, amplitude `(1, i, 0)`, `λ = 1`. `field_axial_zero` evaluates the field at the origin as `(2, 0, 0)`, and `axial_field_ne_zero` follows. `dotProduct_eq_zero_of_beltrami` shows `k · B_k = 0` follows from the eigenvector equation when `λ ≠ 0`; `lam_ne_zero` gives `λ ≠ 0` as soon as `K` is nonempty.

The blueprint record for CI1 matches this, including the period: with exponent `e^{i k·x}` the field is periodic under `2π m`, so the torus is `(ℝ/2πℤ)³`. The wave-1 bullet still says `e^{ik·x}` on `T³` without that period; the record states the change.

Docstring defect, not a false equation: `divTensor_sq_eq_grad` calls the pressure `|W|²/2`. Blueprint CI6 writes `∂_t v + div(v⊗v) + ∇p = div R`, so this identity is the pressure `p = −|W|²/2`. The displayed equality `div(W ⊗ W) = ∇(|W|²/2)` is the one CI1 asks for, and it is the vector-calculus identity.

## `Unification/ConvexIntegration/BeltramiAverage.lean` — SOUND

Main statements: `integral_wave`, `average_outer`, `trigVec_real`, `beltrami_polarization`, `beltrami_average`, `beltrami_average_unit`, `beltrami_average_matrix`.

The torus is `Fin d → AddCircle 1`, and `integral_wave` gives total mass 1. `beltrami_average_unit` is the blueprint formula: for unit polarisations `∑_l |B_{k,l}|² = 1`,

`⟨W_i W_j⟩ = ∑_k (|a_k|² / 2) (Id − ν_k ⊗ ν_k / |ν_k|²)_{ij}`.

`beltrami_average` is the same identity without the unit hypothesis, with the factor `|B|² / 2` kept. The factor `1/2` is `beltrami_polarization`: `Re(B_i conj(B_j)) = (|B|² / (2 |v|²)) (δ_{ij} |v|² − v_i v_j)` whenever `i (v × B) = s B` and `s² = |v|² ≠ 0`. Summing over a set that contains both `k` and `−k` counts each pair twice at `|a|²/2`, which totals `|a|²` times the projector. That is the consistent reading of the blueprint sum.

The blueprint's "no resonant pairs other than `k, −k`" is the hypothesis `hinj`: the wave-vector map is injective on the index set. Cross terms in `⟨W_i conj W_j⟩` vanish unless the wave vectors are equal. The record states this change, and the Lean matches the record.

A non-zero instance of `beltrami_average_unit`: two indices swapped by `σ`, wave vectors `(0,0,1)` and `(0,0,−1)`, amplitude `1`, polarisation `(1, i, 0)/√2` and its conjugate. Then `|B|² = 1`, `s = 1`, and the average is the diagonal matrix `diag(1, 1, 0)`, not zero. The file does not construct this term; the hypotheses are the algebraic ones `axial` already satisfies after normalising `B` by `√2`.

CI1 and CI2 do not share a torus. CI1 uses `e^{i k·x}` and period `2π`. CI2 uses `e^{2π i n·x}` and period `1`. The blueprint record says downstream code must scale `x ↦ x/2π`. No theorem in either file does that rescaling.

## `Unification/ConvexIntegration/InverseDivergence.lean` — SOUND

Main statements: `inverseDivergence`, `symGradCoeff`, `inverseDivergence_transpose`, `inverseDivergence_traceless`, `div_inverseDivergence`, `div_inverseDivergence_eq`, `inverseDivergence_l1_estimate`, `eval_periodic`, `hasDerivAt_eval_line`.

The symbol in `symGradCoeff` is `−i (ξ_i v_j + v_i ξ_j) / (2π |ξ|²)`, which is the blueprint formula `−i (ξ ⊗ v + v ⊗ ξ) / (2π |ξ|²)`. Derivatives multiply coefficients by `2π i ξ`. The symbol identity used by `div_inverseDivergence` simplifies: `2π i · (−i /(2π |ξ|²)) · (|ξ|² v + (ξ·v) ξ) = v + (ξ·v) ξ / |ξ|²`, which is `f + ∇(Δ⁻¹ div f)` with `Δ` the symbol `−4π²|ξ|²`. On a mean-zero, divergence-free field the longitudinal term drops and `div_inverseDivergence_eq` says `div (ℛ f) = f`. Symmetry does not need divergence-free. Tracelessness does: the trace at frequency `ξ` is `−i (ξ·v) / (π |ξ|²)`, as the header says.

`inverseDivergence_l1_estimate`: if every frequency in the support satisfies `|ξ| ≥ μ > 0`, the `ℓ¹` sum of Frobenius norms of the coefficients of `ℛ f` is at most `‖f‖_{ℓ¹} / (π μ)`. The coefficient bound is `|a ⊗ b + b ⊗ a|_F ≤ 2 |a| |b|` applied to `ξ` and `v`, then `2 |ξ| / (2π |ξ|²) = 1/(π |ξ|)`.

Non-zero instance, dimension at least 2: one frequency `e_1`, coefficient `(0,1,0,…)` (and no zero mode). Then `e_1 · v = 0`, so `div ℛ f = f`, and the `(0,1)` entry of the symbol is `−i/(2π) ≠ 0`. In dimension 1 a divergence-free mean-zero trigonometric polynomial is the zero field, because `ξ v = 0` and `ξ ≠ 0` force `v = 0`. `div_inverseDivergence_eq` is then the identity `0 = 0` in dimension 1, and is this transverse example in dimension at least 2.

The blueprint's recorded CI5 section matches the Lean, including the correction that tracelessness and `div ℛ f = f` need divergence-free as well as mean zero. The wave-1 bullet still says `ℛ` takes mean-zero fields to symmetric traceless fields with `div ℛ f = f`. That bullet is behind the record.

Local comment defect: `negLaplaceInv` is documented as the inverse of `−Δ`, "division by `4π²|ξ|²`". The formula multiplies by `−1/(4π²|ξ|²)`, which is `Δ⁻¹` for the symbol `−4π²|ξ|²`. `div_inverseDivergence` calls that operator `Δ⁻¹`, which matches the formula.

## `Unification/ConvexIntegration/Mollify.lean` — SOUND

Main statements: `mollify_holder_le`, `mollify_holder_sup_le`, `mollify_commutator_le`, `mollify_commutator_sup_le`.

`StandardMollifier` is a nonnegative continuous compactly supported kernel of integral 1. Smoothness is not a field. For `0 < ℓ` and `0 < α`,

`‖f ∗ φ_ℓ − f‖_∞ ≤ (∫ φ(y) ‖y‖^α dy) ℓ^α [f]_α`,

and the Constantin–E–Titi commutator is at most `(∫ φ ‖y‖^{2α} dy + (∫ φ ‖y‖^α dy)²) ℓ^{2α} [f]_α [g]_α`, with `[f]_α` equal to `nnHolderNorm`. The commutator is stated for real scalar `f, g`. The Hölder bound is stated for a complete normed space. Both are uniform in `x`. The scaling `φ_ℓ(x) = ℓ^{−d} φ(x/ℓ)` preserves the integral (`integral_mollifierScale`) and multiplies the moment of order `α` by `ℓ^α` (`integral_mollifierScale_norm_rpow`). Compact support plus continuity supplies the integrability the moment uses, so the integral is not the junk value Mathlib gives a non-integrable function.

The file contains no term of type `StandardMollifier`. The hypotheses are satisfiable: on `ℝ`, `φ(x) = max(1 − |x|, 0)` is continuous, supported in `[−1,1]`, nonnegative, and has integral 1; on `ℝ^d` the product of these one-dimensional tents has integral 1. A non-constant Hölder input is the identity function, which is Lipschitz. The blueprint's CI4 bullet and the CI4 record match these two bounds and leave periodic mollifiers optional. That matches the file: the domain is Euclidean space, not the torus.

## `Unification/PlanarNoStretching.lean` — SOUND

Main statements: `triForm_eq_zero_of_isPlanar`, `isPlanar_of_supported_on_first_two`, `stretching_zero_of_isPlanar`, `stretching_zero_of_dim_two`, `stretching_zero_of_plane_embedded`, `stretching_zero_of_dim_le_one`, `stretching_dichotomy`.

`RecordAnomalyD.vortexStretching` is defined as `enstrophyProduction`, which is `−(triForm u u (negLaplacianMode u)).re`. The conjunction "stretching is zero and enstrophy production is zero" is one fact, stated twice. The proof content is `triForm_eq_zero_of_isPlanar`: the complex triad sum is zero, not only its real part. The argument writes a transverse planar mode as a complex multiple of the in-plane normal `n(k) = (k·e₂)e₁ − (k·e₁)e₂`, then sums the resulting cubic form over the six permutations of each closed triad (`six_normal_zero`). A line or a point is the separate lemma `triForm_eq_zero_of_collinear`: incompressibility kills the velocity at every nonzero wavevector on that line.

`IsPlanar` does not force the zero field. On a record domain of dimension 2 every mode field is planar (`isPlanar_of_supported_on_first_two`, the coordinate hypothesis is vacuous), including the real divergence-free field with modes `±(1,0)` and velocity `(0,1)`. `stretching_zero_of_dim_two` gives stretching zero for every real divergence-free field in dimension 2. In dimension 0 or 1 the same vanishing is `stretching_zero_of_dim_le_one`; in dimension 1, incompressibility already kills the velocity at nonzero wavevectors, and the theorem includes that degeneracy.

`stretching_dichotomy` packages three zero statements (planar fields in every dimension; every real divergence-free field in dimension 2; the same in dimension at most 1) with the positive half imported from `RecordAnomalyD.stretching_positive_of_three_le`: for every `d ≥ 3` there is a real divergence-free field with `vortexStretching = 2`. Non-planarity of that witness is the contradiction `2 = 0` against `stretching_zero_of_isPlanar`. The numeral 2 is computed in `RecordAnomalyD` / `RecordAnomaly`, not in this file.

Neither `BRIDGES.md` nor `CONVEX_INTEGRATION_BLUEPRINT.md` mentions this module. `WHY_THREE.md` maps the older three-dimensional names `stretching_zero_2d` and `stretching_positive_3d` in `Unification/RecordAnomaly.lean`. Those are a different formalisation of the same split.

## `Unification/S3Closure/Skeleton.lean` — SOUND

Main statements: `ExcludesType`, `ExcludesTypeIn`, `excludesTypeIn_zero_bracket`, `excludesTypeIn_of_finrank_derived_lt`, `excludesType_of_dimSum_le`, `no_closure_of_excludes`, `s3_no_compact_closure'`, `s3_no_compact_closure`, `KillingCartanInput.toExcludesType`, `dimSum_le_254_strictly_weaker`, `admissible_bound` (in `Casework.lean`).

`s3_no_compact_closure' M F hE` concludes `False` from an `S3RecordModel`, a `CompactClosure` of it, and `ExcludesType M F (16, 14)`. The index `(16, 14)` is `IsA` because `16 = 14 + 2` (`IsA` is `|τ₁ − τ₂| = 2` on the doubled labels). `dimT (16, 14) = 17 * 15 = 255`, the spin `(8, 7)` of the header. The proof shows `M.type (16, 14)` has rank 255, hence is not `⊥`, then calls `no_closure_of_excludes`.

`ExcludesType` is not the conclusion rewritten. `ExcludesTypeIn` says one finite-dimensional Lie algebra admits no injective `G`-equivariant linear map from `M.type τ` into its derived algebra. It does not mention `p_N`, word consistency, or `L²` convergence. `excludesTypeIn_zero_bracket` proves it for the zero bracket and every `IsA` type: the derived algebra is `⊥`, rank 0, and `dimT τ > 0`. `excludesTypeIn_of_finrank_derived_lt` is the same for any bracket whose derived algebra has rank strictly less than `dimT τ` (so rank `≤ 254` excludes `(16, 14)`). `excludesType_of_dimSum_le` is the form that goes through `content` and `finrank_derived_le_dimSum`. The no-go still uses `eventually_projD_ne_zero` (the word `[x₁,x₂]` plus `‖p_N f‖ → ‖f‖`) and `schur_embed_derived` / `schur_injective` (a nonzero equivariant map out of an irreducible type is injective, because its kernel is an invariant submodule).

`KillingCartanInput.toExcludesType` routes the older input through `admissible_bound` (`dimSum ≤ 248`) and `248 < 255`. `dimSum_le_254_strictly_weaker` is a fact about multisets: `{(4, 2)}` is `Admissible3`, has `dimSum = 15 ≤ 254`, and is not `ClassicalOrExceptional`. It does not build a closure.

`S3RecordModel` is a hypothesis, not a constructed space of vector fields. `BRIDGES.md` marks that shape as status (b) and points at the text proof. The Lean no-go applies to whatever inhabits the structure. `acts_nontrivially` requires every nonzero vector of every type to be moved by some bracket, which is stronger than "the type is not central" and is an explicit field of `RecordModel`. The geometric reading stands or falls with that text identification.

`BRIDGES.md`, the Killing–Cartan row, matches this narrowing: `s3_no_compact_closure'` from `ExcludesType M F (16, 14)`, the abelian witness, the dimension cap, and the recovery of `s3_no_compact_closure` as a corollary. One lemma name is off: the row cites `excludesType_of_dimSum_le` for "arbitrary algebras of derived dimension `≤ 254`". That lemma takes a `CompactClosure` and a bound on `dimSum` of `content`. The arbitrary-algebra statement is `excludesTypeIn_of_finrank_derived_lt`.

## Assumptions and risks

Proofs were read and not elaborated. A completed Lean proof is only as strong as what the elaborator accepts; this pass did not run one.

`energyFluxInf` uses Mathlib's `∑'`, which is defined as `0` when the sum is not summable. Every theorem that concludes a flux bound assumes `IsSquareSummable`, where `summable_modeFluxPair` applies.

CI1, CI2, and CI5 use two normalisations of the torus (`2π` against `1`). Each module matches its own record. Nothing yet transports a Beltrami field from `Beltrami.lean` into `BeltramiAverage.lean` or `InverseDivergence.lean`.

The S³ no-go does not construct `S3RecordModel`. Citing `s3_no_compact_closure'` as a theorem about the divergence-free fields on `S³` adds the text identification in `S3_NOGO_PROOF.md`, which is the bridge row's remaining (b).

The numeral `416` and the phrase "CCFS (2008, Eq. 20)" were not checked against that paper. The in-file derivation of the constant was.
