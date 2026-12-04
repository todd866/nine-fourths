# Physlib PR 1: energy and helicity of the Galerkin Euler truncation

Port the conservation theorems in `lean/mathlib/Unification/HelicityGalerkin.lean`, together with the fragment of `lean/mathlib/Unification/Triads.lean` those theorems call. One new Physlib module. No other files. The source Lean stays as it is.

Pins, from `Bridges/PHYSLIB.md`:

| Tree | Lean | Mathlib |
| --- | --- | --- |
| This library | `leanprover/lean4:v4.34.1` | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Physlib `1b49d81f276190985bdbfa272af364e2db43965d` (2026-12-03) | `leanprover/lean4:v4.36.0` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`) |

The pull request is written on the Physlib pin, not by bumping this library.

## Conventions

`Bridges/` contains `PHYSLIB.md` only. There is no copy of Physlib's contributing guide, and no Physlib checkout notes beyond that survey. What follows splits what that survey and the local ports actually show from what this plan assumes.

Read here:

- License is Apache-2.0. The text is reproduced in `PHYSLIB.md`, including the clause that a contribution submitted for inclusion is under that license. No separate contributor agreement is in this repo.
- The Lake library is `Physlib`. Declaration names in the survey omit that prefix: `FluidDynamics.Euler`, `FluidDynamics.NavierStokes`, `FluidDynamics.FluidFlow.SmoothIncompressible`, `ClassicalMechanics.VisViva`.
- Upstream fluid files at the pin, as spelled in the survey: `Physlib/FluidDynamics/CauchyFlow/NavierStokes.lean`, `Physlib/FluidDynamics/Euler/Basic.lean`, `Physlib/FluidDynamics/FluidFlow/Incompressible.lean`.
- Spelling in the ported names: camelCase definitions and structures (`specificOrbitalEnergy`, `pairGravityForce`, `KeplerArc`), snake_case theorems with a camelCase stem (`energy_conserved`, `energy_deriv_zero`, `speedCircular_sq`, `navier_stokes_iff_convective_navier_stokes`), `Is…` predicates (`IsSymmetric`, `IsEigenvector`, `IsDiscrete`).
- Each ported declaration has a docstring. New files in the local ports carry a copyright header. Those headers name the authors of the upstream files. This pull request is not a port of an upstream file, so it gets the submitting author's copyright line, not those headers.
- The pin has `@[informal_lemma]` and `@[physlib_doc]` in `Physlib/Meta`. The survey treats them as upstream attributes, not as something this development must use.
- At the pin, fluid dynamics is the continuum Euler and Navier–Stokes predicates on `Space` and `Time`. The survey records no Galerkin truncation and no helicity invariant there.

Assumed, because the contributing guide is not in the repo:

- Mathlib style on top of the spellings above: one topic per file, a module docstring, `theorem` for the statements a reader looks up, `lemma` for the algebra, no `sorry`.
- Proved statements stay proved. Do not mark them `@[informal_lemma]`. Add `@[physlib_doc]` only if the pin's linter rejects the file without it.
- The AI paragraph in the draft below is the disclosure this plan was asked to use. It is not a quotation of an upstream template.
- Build the new module with the pin's `lake build`. This repo does not list Physlib's CI commands.
- Leave `WithDim`, `Space`, and `Time` out of this file. The survey's ports had to unwrap those wrappers to compile on an older toolchain, and this theorem is an ODE on finitely many Fourier coefficients. Read `Euler/Basic.lean` at the pin; if a reviewer wants the same wrappers, that is a follow-up, not part of the conservation proof.

## 1. Scope

Smallest self-contained statement: on a finite Fourier truncation of the 3D incompressible Euler equation, kinetic energy and helicity are constant along any classical solution that stays divergence-free and conjugate-symmetric.

The truncation is an arbitrary finite `K ⊂ ℤ³` closed under `k ↦ -k`. Time is `ℝ`. A mode is a map `K → (Fin 3 → ℂ)`. The formalisation never builds a function on the 3-torus; the fields are the retained Fourier coefficients.

Divergence-free means `k · û(k) = 0` at every retained mode. Conjugate-symmetric means `û(-k) = conj(û(k))`.

Leray projector, with the source's `k = 0` convention that division by zero in `ℂ` yields `0`, so `P_0` is the identity:

```text
P_k(v) = v - ((k · v) / |k|²) k
```

Projected advection, summed over retained modes with `p + q = k`:

```text
N(a,b)(k) = P_k (∑_{p+q=k} i (q · a(p)) b(q))
```

The ODE is `∂ₜu = -N(u,u)`, as `HasDerivAt` in the finite-dimensional real normed space of all mode maps. The scalar field of the derivative is `ℝ`. Each component is `ℂ` as a real vector space. An overall sign flip of `N` does not affect either proof: both show that a trilinear form vanishes, and the time derivative is proportional to that form. State the sign above, which is the one in the source (`EulerTrajectory.eqn`).

Energy and helicity, with no factor `1/2` and no density:

```text
E(u) = ∑_k ∑_{j < 3} |û(k)_j|²
H(u) = ∑_k conj(û(k)) · (i k × û(k))
```

`E` is real by definition. `H` is defined as a complex sum and then proved equal to its conjugate.

### Theorems and definitions to ship

Public statements:

- `kineticEnergy_nonneg`, `kineticEnergy_eq_zero_iff`: `E` is nonnegative and zero only at the zero field.
- `helicity_isReal`: `conj(H(u)) = H(u)` for every mode field.
- `kinetic_energy_conserved`: `E(u(s)) = E(u(t))`.
- `helicity_conserved`: `H(u(s)) = H(u(t))`.

The solution structure `EulerTrajectory` carries three fields: the curve, divergence-freeness at every time, conjugate symmetry at every time, and the ODE. Energy uses both constraints. Helicity's cancellation uses conjugate symmetry of `u` (so that `curl u` is conjugate-symmetric) and divergence-freeness of `curl u`, which holds for every mode field. Keep both hypotheses on the structure so the two theorems share one notion of solution.

Supporting definitions, all of which the two conservation proofs use:

- From `Triads.lean`, through `energy_conservation` (source lines 77–570), only: `WaveVec`, `Vec3C`, `Truncation` with `neg`, `neg_val`, `neg_neg`, `negEquiv`, `cDot`, `kDot`, `waveNormSq`, `vecConj`, `leray`, `ModeField`, `IsIncomp`, `IsReal`, `advectRaw`, `navierQuad`, `triForm`, `closedTriads`.
- Lemmas on that prefix: `cDot_comm`, `cDot_add_left`, `cDot_smul_right`, `cDot_zero_left`, `cDot_zero_right`, `cDot_sum_right`, `cDot_leray_of_incomp`, `kDot_zero_right`, `kDot_neg`, `kDot_add_left`, `kDot_add_right`, `kDot_smul`, `waveNormSq_neg`, `vecConj_vecConj`, `vecConj_smul`, `conj_cDot`, `leray_zero`, `leray_add`, `leray_smul`, `leray_sum`, `leray_neg`, `triForm_eq_triad_sum`, `triForm_eq_triad_sum_of_solenoidal_real`, `triForm_skew_last_two`, `energy_conservation`.
- From `HelicityGalerkin.lean`, from `cross3` through `helicity_conserved` (source lines 60–626): `cross3` and `cross3_apply_{zero,one,two}`, `cross3_antisymm`, `cross3_neg_left`, `cross3_neg_right`, `cross3_toC_vecConj`, `cDot_neg_right`, `toC`, `kDot_eq_cDot`, `toC_add`, `toC_neg`, `toC_zero`, `conj_toC`, `cDot_cross3_antisymm`, `triple_product`, `iP`, `iP_eq_cDot`, `iP_conj_symm`, `iP_neg_left`, `iP_neg_right`, `iP_navierQuad`, `iP_swap`, `iP_self_coe`, `curlMode`, `curlU`, `kDot_curlMode`, `curlU_incomp`, `curlMode_neg_conj`, `curlU_real`, `curlU_neg`, `iP_curl_symm`, `triadSwap`, `triadCyc`, `triads_mem_swap`, `triads_mem_cyc`, `sum_triads_comp`, `sixfold_sum`, `triadHel`, `triad_helicity_antisymm`, `triadHel_six_eq_zero`, `triForm_curl_eq_sum`, `triForm_curl_self_eq_zero`, `kineticEnergy`, `helicity`, the three positivity and reality theorems, `coordMap`, `hasDerivAt_coord`, `hasDerivAt_const_mul`, `hasDerivAt_conj_prod`, `hasDerivAt_iP`, `const_of_hasDerivAt_zero`, `EulerTrajectory`, `coordDeriv`, `energy_rate_zero`, `kinetic_energy_conserved`, `hasDerivAt_curl_coord`, `helicity_rate_zero`, `helicity_conserved`.

If a copied proof calls a lemma not on these lists, add that lemma from the same two files and stop. Do not continue into `Triads.lean` past `energy_conservation`, and do not continue into `HelicityGalerkin.lean` past `helicity_conserved`.

Energy cancellation is skew-symmetry of the trilinear form in its last two arguments: `T(a,u,u) = -T(a,u,u)`, hence `T(a,u,u) = 0`. Helicity cancellation is different: the six orderings of one closed triad sum to zero, by the cyclic triple-product identity, using `p + q + r = 0`. Pairwise cancellation is the energy argument. It is not the helicity argument.

No proof in either source file uses `sorry`, the `admit` tactic, or `native_decide`.

### Leave out

- `triad_term_antisymm`. It is proved and printed in the axiom list, and the module docstring credits it for energy. The proof that `kinetic_energy_conserved` calls is `Triads.energy_conservation`.
- The Beltrami section: `pairField` through `helicity_indefinite`, including `axialTrunc`. That is the sign-indefiniteness of `H`. It is a separate theorem and is not used by conservation.
- The planar section: `IsPlanarTrunc`, `IsPlanar`, `planar_helicity_eq_zero`, `enstrophy` and its two theorems, `stretchTerm`, `curl_navierQuad`, `planar_stretchTerm_eq_zero`, `PlanarTrajectory`, `planar_enstrophy_conserved`. That is enstrophy on a planar truncation. It is the only place the `module` tactic appears.
- Cross-product lemmas used only by those two sections: `cross3_self`, `cross3_zero_right`, `cross3_add_left`, `cross3_add_right`, `cross3_smul_right`, `cross3_sum_right`, `cross3_vecConj`, `cross3_leray`, `cross3_cross3`, and `cDot_neg_left`.
- From the prefix of `Triads.lean`, even though they sit above line 570: `kDotReal` and its lemmas, `viscousTerm`, `symTriForm`, `couplingPairs`, `navierQuad_eq_pair_sum`, `navierQuad_preserves_incomp`, `navierQuad_preserves_real`, `leray_incomp`, `waveNormSq_pos_of_ne_zero`, `waveNormSq_complex_ne_zero`, `SolenoidalRealSpace`, both `FiniteDimensional` instances, `triForm_isReal`, `triForm_im_zero`, and the vector lemmas not in the include list (`cDot_add_right`, `cDot_smul_left`, `kDot_zero_left`, `kDot_rsmul`, `kDot_sum_right`, `vecConj_add`, `vecConj_sum`, `vecConj_rsmul`, `vecConj_zero`, `conj_kDot`, `vecConj_leray`).
- Everything in `Triads.lean` from `phaseFactor` (line 576) onward: spatial translations, the viscous term, and the finite witness. The continuum-bridge structure at the end of that file stays out. This pull request does not identify the ODE with `FluidDynamics.Euler`.
- The absolute-equilibrium measure. Kraichnan's paper builds that Gaussian on these two invariants. It is not a theorem in the source.
- Knotting of vortex lines. Moffatt's paper is the citation for the conserved integral. The linking interpretation is not a theorem in the source.
- `Mathlib.Data.Matrix.Basic`. `Triads.lean` imports it for the witness, which this pull request does not copy.

`navierQuad_preserves_incomp` and `navierQuad_preserves_real` are the tangency lemmas: `N` sends the constrained subspace to itself. The conservation theorems quantify over curves that already lie in that set, so they do not need tangency. Add those two lemmas if a reviewer wants `N` as a vector field on the subspace. That addition is still inside the prefix of `Triads.lean`. It does not pull in the material from line 576 on.

Suggested module docstring, in place of the source header:

```text
Spectral Galerkin truncation of the 3D incompressible Euler equation on a finite
negation-closed set of wavevectors in ℤ³.

The truncated field ∂ₜu = -N(u,u) conserves kinetic energy and helicity.
Energy is the squared ℓ² norm of the Fourier coefficients. Helicity is the
Fourier form of ⟨u, curl u⟩ and is real-valued. No sign is claimed for helicity.
```

## 2. Renaming and namespace

### Namespace

Default, unless the pin's sources disagree:

- File: `Physlib/FluidDynamics/Galerkin/Euler.lean`
- Namespace: `FluidDynamics.Galerkin`

`FluidDynamics.Euler` is recorded in the survey as a declaration in `Euler/Basic.lean`, next to `FluidDynamics.NavierStokes`. Nesting a namespace under that name collides if `Euler` is a `def` or a `structure`. A sibling module also leaves the continuum predicate untouched.

Check before adding the file: open `Physlib/FluidDynamics/Euler/Basic.lean` at `1b49d81f` and read the `namespace` line. If `Euler` is already a namespace, use `FluidDynamics.Euler.Galerkin` and `Physlib/FluidDynamics/Euler/Galerkin.lean` instead.

Imports for the new file:

```lean
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
```

`linear_combination` and `fin_cases` reach the source files through other imports. On a fresh module they need their own imports. Drop `Mathlib.Tactic.Module`, `Mathlib.Data.Matrix.Basic`, and the trigonometric, field-simp, and dimension imports from `Triads.lean`.

Open `Finset` and `scoped BigOperators`. Do not open `Matrix`.

### Renaming map

Definition stems. A lemma is renamed by substituting these stems and keeping the snake_case tail (`triForm_skew_last_two` becomes `triadForm_skew_last_two`, `iP_navierQuad` becomes `l2Pairing_projectedAdvection`, `curlU_real` becomes `curlField_conjSymmetric`).

| Source | Physlib-style name |
| --- | --- |
| `WaveVec` | `WaveVector` |
| `Vec3C` | `Amplitude` |
| `Truncation` | `GalerkinTruncation` |
| `Truncation.K` | `modes` |
| `cDot` | `dot` |
| `kDot` | `waveDot` |
| `waveNormSq` | `waveNormSq` |
| `vecConj` | `conjAmp` |
| `leray` | `lerayProj` |
| `ModeField` | `GalerkinField` |
| `IsIncomp` | `IsDivergenceFree` |
| `IsReal` | `IsConjugateSymmetric` |
| `advectRaw` | `advectionSum` |
| `navierQuad` | `projectedAdvection` |
| `triForm` | `triadForm` |
| `closedTriads` | `closedTriads` |
| `cross3` | `cross` |
| `toC` | `waveCoe` |
| `iP` | `l2Pairing` |
| `curlMode` | `curlAmp` |
| `curlU` | `curlField` |
| `triadHel` | `triadHelicity` |
| `triadSwap` | `triadSwap` |
| `triadCyc` | `triadCyc` |
| `kineticEnergy` | `kineticEnergy` |
| `helicity` | `helicity` |
| `EulerTrajectory` | `EulerSolution` |
| `coordMap` | `coordCLM` |

`dot` is bilinear: no conjugate. `l2Pairing` is the sesquilinear sum `∑ conj(a) * b`. Neither is Mathlib's `inner`. Keeping that split is the point of the names. Wavevectors stay `Fin 3 → ℤ`. Do not recast them as `EuclideanSpace`; the Newtonian port uses `EuclideanSpace ℝ (Fin d)` for real vectors, and an integer wavevector is not that space.

Names that the stem rule would blur:

| Source | Physlib-style name | What it says |
| --- | --- | --- |
| `energy_conservation` | `triadForm_self_eq_zero` | `T(a,u,u) = 0` for divergence-free conjugate-symmetric `u` |
| `triForm_curl_self_eq_zero` | `triadForm_curl_self_eq_zero` | `T(u,u,curl u) = 0` |
| `triple_product` | `scalarTripleProduct_cyclic` | the cyclic sum equals `(x · (y × z)) (w · v)` |
| `triad_helicity_antisymm` | `triadHelicity_antisymm` | six orderings of one triad sum to zero |
| `triadHel_six_eq_zero` | `triadHelicity_six_eq_zero` | the same identity on retained modes |
| `kineticEnergy_nonneg` | `kineticEnergy_nonneg` | |
| `kineticEnergy_eq_zero_iff` | `kineticEnergy_eq_zero_iff` | |
| `helicity_isReal` | `helicity_eq_conj` | |
| `energy_rate_zero` | `kineticEnergy_deriv_zero` | the `ℓ²` pairing has derivative zero |
| `helicity_rate_zero` | `helicity_deriv_zero` | |
| `kinetic_energy_conserved` | `kineticEnergy_conserved` | `E(s) = E(t)` |
| `helicity_conserved` | `helicity_conserved` | `H(s) = H(t)` |

`kineticEnergy_deriv_zero` matches the pin's `energy_deriv_zero` / `energy_conserved` pair: the derivative lemma and the constancy theorem stay distinct.

Docstrings on `kineticEnergy_conserved` and `triadForm_self_eq_zero` cite Kraichnan 1973. Docstrings on `helicity_conserved`, `helicity_eq_conj`, and `triadHelicity_antisymm` cite Moffatt 1969. State the nondimensional normalisation (no `1/2`) in the `kineticEnergy` docstring so a later edit does not insert that factor on one invariant only.

## 3. Dependencies

`HelicityGalerkin.lean` imports `Unification.Triads`, and `Triads.lean` begins by importing two further project modules. Those imports are for the development from `phaseFactor` onward. The conservation cone does not mention them. Depending on `Triads.lean` would still compile them in, and they are not Physlib material.

Inline the cone. Do not import `Triads.lean`, and do not import `HelicityGalerkin.lean`.

The inlined Triads fragment is the closed-triad expression for the trilinear form (`triForm_eq_triad_sum`, `triForm_eq_triad_sum_of_solenoidal_real`), its skew-symmetry in the last two slots, and `energy_conservation`. Helicity uses that expression with `curl u` in the last slot (`triForm_curl_eq_sum`). Energy uses `energy_conservation` inside `energy_rate_zero`. Both then differentiate the `ℓ²` pairing along the ODE.

`triForm_eq_triad_sum` is long and purely reindexing: negation is a bijection of `K`, the convolution becomes the condition `p + q + r = 0`, and Leray drops out of the last slot once that slot is divergence-free. It has to be copied. There is no smaller interface that already exists on the Physlib pin: the survey's Euler declaration is the continuum PDE, not this finite sum.

The differentiation layer (`coordCLM`, `hasDerivAt_l2Pairing`, `const_of_hasDerivAt_zero`, the curl-component derivative) is local to the new file. It is ordinary one-variable calculus on a finite product of copies of `ℂ`.

Out of the inline, on purpose, and already listed in §1: viscosity, translations, the witness, Matrix, and the tangency lemmas.

## 4. Version risk

This worktree has no Mathlib `v4.36.0` sources. Nothing below is a confirmed rename. It is the list of call sites to retypecheck on the pin, in the order they are likely to fail.

`PHYSLIB.md` already records the gap: Lean 4.35.0 lies between 4.34.1 and 4.36.0, so this is not a single-release bump. The same note ties the `module` tactic and parts of `Physlib.Meta` to `Lean.Elab` changes on 4.36, and it records `grind` as common in the 4.36 tree. This pull request uses neither `module` nor `grind` once the planar section is omitted.

### Deriv

Highest risk. The source differentiates by hand.

- `HasDerivAt.sum` is called with named binders `(u := Finset.univ) (x := t) (A := …) (A' := …)`, twice nested, in `hasDerivAt_iP`. A rename of the lemma or of those binder names breaks the call with the statement unchanged. Rewrite positionally if the names differ.
- `HasDerivAt.star`, written `hf.star`, from `Mathlib.Analysis.Calculus.Deriv.Star`, in `hasDerivAt_conj_prod`. Confirm the import path and that `star` still yields `star f'`.
- `is_const_of_deriv_eq_zero` from `Mathlib.Analysis.Calculus.MeanValue`, called as `(fun x => (h x).differentiableAt)`, then `(fun x => (h x).deriv)`, then the two times. Confirm that two-point shape. If only an interval form remains, the same two proofs still close it.
- `coordMap : ModeField →L[ℝ] ℂ`, with fields `toFun`, `map_add'`, `map_smul'`, `cont`, and `cont` proved by `continuous_apply`. Then `hasFDerivAt` and `comp_hasDerivAt`. The `map_smul'` proof uses `Complex.real_smul`.
- The `NormedSpace ℝ` instance on `K → (Fin 3 → ℂ)`. The source imports `Mathlib.Topology.Algebra.Module.FiniteDimension` for that chain. If the file fails before any tactic runs, fix this import first. Keep the scalar field `ℝ`. A `ℂ`-linear map is the wrong structure: conjugation in `l2Pairing` is real-linear, not complex-linear.

`fun_prop` does not appear in `HelicityGalerkin.lean` or in the Triads cone. Do not rewrite this calculus onto `fun_prop` while porting. On the 4.36 tree the `@[fun_prop]` inventory moved with the rest of the tactic work the survey describes, and a rewrite is a second review.

### Finset sums

- `Finset.cons_induction` in `leray_sum` and `cross3_sum_right`. The cross-product sum is not in the cone; `leray_sum` is.
- `Equiv.sum_comp`, for `negEquiv` inside `triForm_eq_triad_sum` and for `triadSwap` / `triadCyc` inside `sum_triads_comp`. If that lemma is gone, the replacement is `Fintype.sum_equiv` or `Finset.sum_equiv`. Three call sites.
- `Fintype.sum_prod_type` in `triForm_eq_triad_sum`. Confirm which module exports it. `Fintype.sum_prod_type'` is only in `navierQuad_eq_pair_sum`, which is not copied.
- `Finset.sum_neg_distrib` (`iP_neg_left`, `iP_neg_right`, `cDot_neg_right`, `kDot_neg`). Confirm the name.
- `Finset.sum_eq_zero_iff_of_nonneg` in `kineticEnergy_eq_zero_iff`, with `Complex.normSq_nonneg` and `Complex.normSq_eq_zero`.
- `Finset.sum_filter`, `sum_congr`, `sum_add_distrib`, `sum_comm`, `mul_sum`, `sum_eq_zero`.
- `open scoped BigOperators`, so that `∑` still elaborates.

`positivity` does not appear in either source file of this proof. The local Newtonian port of 4.36 code does use `by positivity`, and `PHYSLIB.md` records that port as compiling on 4.34.1, so the tactic exists at both pins. The lemma pack behind it is what drifts. This proof uses `Finset.sum_nonneg` and `Complex.normSq_nonneg` instead. Leave it that way.

### Inner product

No Mathlib inner product is used. `dot` is a bilinear sum of products. `l2Pairing` applies `starRingEnd ℂ` on the left factor and sums.

Call sites to confirm: `starRingEnd_self_apply`, `map_sum`, `map_mul`, `Complex.conj_ofReal`, `Complex.conj_I`, `Complex.normSq_eq_conj_mul_self`, `Complex.ofReal_sum`, `Complex.I_sq`, `Complex.I_mul_I`.

The Newtonian port imports `Mathlib.Analysis.InnerProductSpace.PiL2` for a different development. Do not route `l2Pairing` through `inner` in this pull request. Mathlib's conjugate slot, and the names `inner_smul_left` and `inner_conj_symm`, are the sort of API a two-release bump edits, and the bilinear `dot` would become wrong if it were switched to that inner product.

### Matrix

Not on this path. `Triads.lean` imports `Mathlib.Data.Matrix.Basic` and opens `Matrix` for the witness section. Drop both. There is no `Matrix.mul`, `dotProduct`, or matrix-notation literal in the cone.

### Tactics that should survive

`ring`, `linear_combination`, `abel` (`triads_mem_cyc`), `norm_num` (`energy_conservation`, `triForm_curl_self_eq_zero`), `fin_cases`, `exact_mod_cast` (`kinetic_energy_conserved`). `div_mul_cancel₀` appears in `leray_incomp`, which is not copied. The one algebraic step to read by hand after the port is `triad_helicity_antisymm`: it is a `linear_combination` of two instances of `scalarTripleProduct_cyclic`. Copy it, then rename.

## 5. Draft pull request

Title: Energy and helicity conservation for the spectral Galerkin truncation of 3D incompressible Euler

```markdown
## Summary

Adds `FluidDynamics.Galerkin` (file `Physlib/FluidDynamics/Galerkin/Euler.lean`): the spectral Galerkin truncation of the 3D incompressible Euler equation on a finite set of wavevectors in `ℤ³` closed under negation.

The equation is the ODE `∂ₜu = -N(u,u)` on the finitely many retained Fourier coefficients, where `N` is the Leray projection of `∑_{p+q=k} i (q · û(p)) û(q)`. Along any classical solution that stays divergence-free (`k · û(k) = 0`) and conjugate-symmetric (`û(-k) = conj û(k)`):

- kinetic energy `E(u) = ∑ |û(k)|²` is constant, and `E(u) = 0` only at `u = 0`;
- helicity `H(u) = ∑ conj(û(k)) · (i k × û(k))` is real and constant.

Energy cancels because the Euler trilinear form is skew in its last two arguments. Helicity cancels because the six orderings of each closed triad sum to zero. The result is stated for every finite negation-closed truncation, including those that keep the zero mode.

This does not include the absolute-equilibrium measure, a planar enstrophy statement, or a comparison with the continuum Euler predicate already in `FluidDynamics.Euler`.

## References

Kraichnan, R. H. (1973). Helical turbulence and absolute equilibrium. *Journal of Fluid Mechanics*, 59, 745–752.

Moffatt, H. K. (1969). The degree of knottedness of tangled vortex lines. *Journal of Fluid Mechanics*, 35, 117–129. https://doi.org/10.1017/S0022112069000991

## Test plan

- [ ] `lake build` the new module on Lean 4.36.0 / Mathlib v4.36.0
- [ ] `#print axioms` on `kineticEnergy_conserved` and `helicity_conserved`
- [ ] No `sorry`

## Use of AI

This formalisation was drafted with AI models and reviewed by a human.

Human review:
```

The human-review line is empty for the author. Suggested branch name, not created here: `fluid-galerkin-euler-invariants`.

Copyright header on the new Lean file:

```lean
/-
Copyright (c) <year> <author>. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
```

## 6. References

### Kraichnan 1973

R. H. Kraichnan, “Helical turbulence and absolute equilibrium”, *Journal of Fluid Mechanics* **59**, 745–752 (1973).

The title, year, journal, volume, and first page are the citation requested for this plan, and they are the standard entry for the paper in which the absolute equilibria of the truncated 3D Euler equation are built on energy and helicity. The closing page 752 is that standard pagination. It was not re-fetched from the publisher in this session. The DOI usually given for this article, `10.1017/S0022112073001837`, is also not re-fetched here: it does not appear in this repo's Crossref logs, and a live lookup was not run. Confirm the closing page and the DOI on the publisher page, then add the DOI to the pull-request text.

A different Kraichnan paper is in `turbulence-ninefourths/collapse/references.bib`: “Inertial ranges in two-dimensional turbulence”, *Physics of Fluids* **10**, 1417–1423 (1967). That is not the reference for this theorem.

What the 1973 paper contributes, and what the pull request proves: the paper's equilibria assume that the truncation conserves energy and helicity. The module proves that conservation. It does not prove the Gaussian measure or the equilibrium spectra.

### Moffatt 1969

H. K. Moffatt, “The degree of knottedness of tangled vortex lines”, *Journal of Fluid Mechanics* **35**, 117–129 (1969). DOI `10.1017/S0022112069000991`.

Checked against local sources:

- `Unification/HelicityGalerkin.lean` states the same journal, volume, pages, and DOI.
- `biosystems-whole/archive/manuscript-stale-20261203/references.bib` (`moffatt1969knottedness`) has the same author, title, journal, year, volume, pages, and DOI.
- `biosystems-whole/REFERENCES_CHECKED.md` lists a Crossref resolution of that DOI on 3 December 2026. The title Crossref returned is “The degree of knottedness of tangled vortex lines”, status PASS. That log does not reprint the pages. This session did not repeat the HTTP call.

The paper shows that the helicity integral is invariant for the incompressible Euler equation and interprets it as the linking of vortex lines. The pull request cites it for the invariant. The linking interpretation is not formalised.

## Assumptions left for the author

- The namespace is `FluidDynamics.Galerkin` until `Euler/Basic.lean` at the pin says `Euler` is a namespace.
- Kraichnan's closing page and DOI still need a publisher check.
- `WithDim` / `Space` / `Time` stay out unless review asks for them.
- Tangency of `N` to the divergence-free conjugate-symmetric set stays out unless review asks for it.
- `#print axioms` is in the source file and was not executed in this session.
