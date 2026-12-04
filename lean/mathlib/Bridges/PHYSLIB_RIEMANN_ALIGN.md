# Coordinate Riemann: Physlib and this repository

Checked 4 December 2026. Planning note only. No Lean was edited and nothing was compiled.

`gh` is installed and not logged in (`gh auth status` reports no GitHub host), so the upstream reads are HTTPS GETs of the public GitHub API and of raw files. Nothing was posted.

Physlib is [`leanprover-community/physlib`](https://github.com/leanprover-community/physlib). [#2259](https://github.com/leanprover-community/physlib/pull/2259), “feat(PhyslibAlpha): add Riemann tensor for the gravity library Split 2 from 2132”, merged 2026-12-04T07:31:38Z. Merge commit [`2435b1b511c49761288d393e342fce50f57a90e2`](https://github.com/leanprover-community/physlib/commit/2435b1b511c49761288d393e342fce50f57a90e2). Head branch `riemann-tensor` at `84779c376088deb3d04e38b3308da365a5e41757`. Author `BishopWolf`. Labels `PhyslibAlpha`, `large`. The `riemannComp` formula below was read again from `master` after that merge.

`master` at the check: [`288280da297258100689f699a7ec5b7829ddc755`](https://github.com/leanprover-community/physlib/commit/288280da297258100689f699a7ec5b7829ddc755) (2026-12-04T08:40:51Z, “feat: Add PhyslibAlpha handbook (#2200)”). That commit is later than the merge. `PhyslibAlpha/Relativity/General/` on this `master` contains `CoordinateMetric/`, `Riemann/`, and `Schwarzschild/`. `CoordinateMetric/` contains `Basic.lean`, `Christoffel.lean`, `CovariantRiemann.lean`, `Riemann.lean`, and `ToRiemannTensor.lean`. There is no Ricci file there.

## What was read

On `master`, the merged modules of #2259: `CoordinateMetric/Basic.lean`, `Christoffel.lean`, `Riemann.lean`, `CovariantRiemann.lean`, `ToRiemannTensor.lean`, `Riemann/Basic.lean`, `Riemann/OfConnection.lean`, `SpaceAndTime/SpaceTime/Derivatives.lean` (the new local calculus), and the pre-existing `Physlib/SpaceAndTime/SpaceTime/Derivatives.lean` (`deriv` and `deriv_eq`), `Physlib/SpaceAndTime/SpaceTime/Basic.lean` (`abbrev SpaceTime`), `Physlib/Relativity/MinkowskiMatrix.lean`, and `Lorentz.Vector` in `Physlib/Relativity/Tensors/RealTensor/Vector/Basic.lean` (`structure Vector`, `valLinearEquiv`, `basis`, `basis_apply`). `MatrixDeriv.lean`, `Tensors/Reindexing.lean`, and the bibliography hunk were seen as file names and sizes in the pull-request file list. Their proofs were not read line by line.

[#2132](https://github.com/leanprover-community/physlib/pull/2132), “feat(PhysLibAlpha): Full Gravitation theories formalization”, is open and draft. Updated 2026-12-02T22:43:02Z. Head `gravity` at `2aad903754d14c2bdb5db837b6184131210efb52`. Labels `awaiting-author`, `large`. The file list is 118 files. The bodies read from that head are the four files under `PhyslibAlpha/Relativity/Tensors/Ricci/`, `Tensors/Einstein/EinsteinTensor.lean`, `General/Bianchi/Basic.lean`, `General/Bianchi/Chart.lean`, `General/Bianchi/Contracted.lean`, and `Relativity/Metrics/CoordinateMetric.lean`. [#2225](https://github.com/leanprover-community/physlib/pull/2225) was read as metadata and a file list. It is split 1, merged 2026-12-01T09:27:56Z, and it adds analysis and calculus modules, not curvature.

In this repository: `Unification/Geometry.lean` (`firstKind`, `gamma`, `riemann`, `ricci`, `scalarCurvature`, `gamma_symm`, `riemann_skew`, `first_bianchi`), `Unification/Jacobson.lean` (`minkowskiMatrix`), `Bridges/LORENTZ_CURVATURE_PLAN.md`, `Bridges/LORENTZ_UPSTREAM_STATUS.md`, `Bridges/PHYSLIB.md`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and `Unification/Physlib/Lorentz.lean` (the port of `minkowskiMatrix`).

## 1. Convention match

The two coordinate formulas agree. The correspondence is equality of components after transporting the index type and using symmetry of \(g\). There is no sign to insert in the \((1,3)\) tensor, and there is no permutation of its four indices.

**Index type and dimension.** `Unification.Geometry.Metric d` is a metric on the chart `Fin d → ℝ`. The integer `d` is the spacetime dimension. Time is the slot `0`. `GeneralRelativity.CoordinateMetric d` is a metric on `SpaceTime d`, and `abbrev SpaceTime (d : ℕ := 3) := Lorentz.Vector d`. `Lorentz.Vector d` is a one-field structure whose `val` has type `Fin 1 ⊕ Fin d → ℝ`, with linear equivalence `valLinearEquiv` to that function type. Their integer `d` is the number of spatial directions. The default `CoordinateMetric 3` is 1+3 dimensions. Our `Metric 4` is the same spacetime. The index equivalence \(e : \mathrm{Fin}\,(d+1) \simeq \mathrm{Fin}\,1 \oplus \mathrm{Fin}\,d\) sends `0` to `Sum.inl 0` and sends `i+1` to `Sum.inr i`.

**Christoffel symbols.** Both are the Levi-Civita symbols of the second kind, symmetric in the two lower indices.

Physlib, `CoordinateMetric.christoffel x k i j`:

```text
Γ^k_{ij} = (1/2) ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})
```

This repository, `gamma m a b c`, with `firstKind m e b c` the factor in parentheses:

```text
Γ^a_{bc} = ∑_e g^{ae} · (1/2) (∂_b g_{ec} + ∂_c g_{eb} − ∂_e g_{bc})
```

Put `(k,i,j,l) = (a,b,c,e)`. The last term is the same expression, `−∂_e g_{bc}`. The first two terms agree once `g_{ec} = g_{ce}` and `g_{eb} = g_{be}`. Both developments have that symmetry (`Metric.symm`, and `CoordinateMetric.symm` as `gComp_symm`). `gamma_symm` and `christoffel_symm` are the same statement, `Γ^a_{bc} = Γ^a_{cb}`.

**Partial derivative.** `D i` on a smooth scalar is `fderiv ℝ` at `p` along `Pi.single i 1`. `SpaceTime.deriv`, written `∂_ μ`, is `fderiv ℝ` along `Lorentz.Vector.basis μ`, and `basis_apply` says `basis μ ν = if μ = ν then 1 else 0`. Under \(e\) and `valLinearEquiv`, `D` and `∂_` are the same directional derivative. `D_comm` and `SpaceTime.deriv_comm_at` are both Schwarz symmetry of mixed seconds. Theirs is stated for a function that is `ContDiffAt ℝ 2` at the point. Ours is stated for every element of `Scalar d`, whose carrier is `ContDiff ℝ ∞` on all of `ℝᵈ`.

**Riemann, index order and sign.** Both use the commutator convention written in the Physlib module docstring, \([\nabla_μ, \nabla_ν] V^ρ = R^ρ{}_{σμν} V^σ\).

Physlib, `CoordinateMetric.riemannComp x ρ σ μ ν`:

```text
R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} − ∂_ν Γ^ρ_{μσ} + ∑_l (Γ^ρ_{μl} Γ^l_{νσ} − Γ^ρ_{νl} Γ^l_{μσ})
```

This repository, `riemann m a b c t`:

```text
∂_c Γ^a_{tb} − ∂_t Γ^a_{cb} + ∑_e (Γ^a_{ce} Γ^e_{tb} − Γ^a_{te} Γ^e_{cb})
```

These are the same expression under `(a,b,c,t) = (ρ,σ,μ,ν)`. So

```text
ev p (riemann m a b c t) = C.riemannComp x (e a) (e b) (e c) (e t)
```

when the metric data correspond, as in section 2. `riemann_skew` is their `riemannComp_skew_last`: \(R^a{}_{bct} = -R^a{}_{btc}\). `first_bianchi` is their `riemannComp_first_bianchi`, the same cycle on the three lower indices:

```text
R^a_{bct} + R^a_{ctb} + R^a_{tbc} = 0
```

`CoordinateMetric.riemann` packages `riemannComp` as an up-down-down-down tensor via `riemannOfConnection`. The component identity is the bridge. The tensor identity is that component identity plus `riemann_basis_repr_apply`.

**Metric signature.** `Jacobson.minkowskiMatrix` and `Geometry.sign` are \(\mathrm{diag}(-1,+1,\ldots,+1)\) on `Fin d`. Physlib `minkowskiMatrix` is \(\mathrm{diag}(+1,-1,\ldots,-1)\) on `Fin 1 ⊕ Fin d` (`as_diagonal` is `diagonal (Sum.elim 1 (-1))`). `CoordinateMetric.minkowski` is the constant field built from that matrix (`η' d` and `η d`). Transported along \(e\), the two Minkowski matrices are negatives of each other.

Replacing \(g\) by \(-g\) replaces \(g^{μν}\) by \(-g^{μν}\) and \(∂g\) by \(-∂g\), so \(\Gamma\) is unchanged and the \((1,3)\) Riemann tensor is unchanged. The bridge for `riemann` therefore has no extra minus when one side is fed our Minkowski matrix and the other is fed theirs: both constant metrics have vanishing Christoffel symbols and vanishing Riemann tensor (`riemannComp_const` on their side; `D_const` on ours). The lowered tensor does pick up the sign. `covariantRiemannComp x ρ σ μ ν` is \(\sum_a g_{ρa}\, R^a{}_{σμν}\). This repository does not define that \((0,4)\) tensor. When the component functions of \(g\) agree, `covariantRiemannComp` equals that contraction of `riemann`. When the component functions differ by the signature flip \(g \mapsto -g\), the \((1,3)\) tensors still agree and the lowered tensors differ by a sign.

Last-pair skew and the algebraic first Bianchi of the lowered components hold at every point (`covariantRiemannComp_skew_last`, `covariantRiemannComp_first_bianchi`). First-pair skew and pair exchange, `covariantRiemannComp_skew_first` and `covariantRiemann_pair_symm` (`R_{ρσμν} = R_{μνρσ}`), are stated for a `C²` metric at an interior point of `domain`. `ToRiemannTensor` packs those into `RiemannTensor`, whose fields are `skew_last`, `pair_symm`, and `first_bianchi`. That structure is the algebraic \((0,4)\) tensor. It is not a coordinate formula, and it does not know about `Geometry.riemann` until the lowering bridge is stated.

`domain` is the set on which \(g\) and \(g^{-1}\) contract to \(\delta\). Our `Metric.inverse` is the same contraction on the whole chart, with `det g(p) ≠ 0` at every point. Their Christoffel and `riemannComp` formulas are written at every point of `SpaceTime d`. The inverse-metric lemmas that mention `domain` are not hypotheses of `riemannComp_skew_last` or `riemannComp_first_bianchi`.

## 2. Can the coordinate Riemann tensors be proved equal?

Yes. The statement is a comparison of real numbers at a point, in a namespace such as `Unification.Physlib`. It is not definitional. The proof is the index transport \(e\), symmetry of \(g\) for the two spellings of \(\Gamma\), and the chain rule along `valLinearEquiv` for `fderiv`.

A usable hypothesis is: the transported components of \(g\) and of \(g^{-1}\) agree on a neighbourhood of the point. Neighbourhood agreement gives \(∂g\), hence \(\Gamma\), on that neighbourhood, hence \(∂\Gamma\) at the point. Pointwise agreement of \(g\) alone does not determine \(\Gamma\). `CoordinateMetric.riemann_eq_riemannOfConnection` is `rfl`, so the tensor form follows from the component form.

Two different theorems go by that description.

**Equality with the upstream declaration.** The goal mentions `GeneralRelativity.CoordinateMetric.riemannComp`. That definition calls `gComp`, which is `(Tensor.basis _).repr` of an `ℝT[d, .down, .down]` tensor, and `∂_`, which is `SpaceTime.deriv`. Stating it requires `PhyslibAlpha` on the Lake path.

`lean/mathlib/lake-manifest.json` has no Physlib package. The only direct requirement in `lakefile.toml` is Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. `lean-toolchain` is `leanprover/lean4:v4.34.1`. There is no Physlib revision in the manifest to bump.

The Physlib source pin recorded in `Bridges/PHYSLIB.md` is the shallow checkout `1b49d81f276190985bdbfa272af364e2db43965d`, committed 2026-12-03T05:31:33Z. A raw GET of `PhyslibAlpha/Relativity/General/CoordinateMetric/Riemann.lean` at that commit returns 404. That checkout is already on `leanprover/lean4:v4.36.0` with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`). Current `master` uses the same toolchain and the same Mathlib revision. Moving the documented checkout from `1b49d81` to `2435b1b` or to `288280da` makes the source files available to a port. It does not make `import PhyslibAlpha...` elaborate.

Compiling a theorem that names the upstream declaration means adding a `[[require]]` of `leanprover-community/physlib` at a revision that contains the file (`2435b1b` or later; `288280da` still has the formula), and moving this library from Lean `v4.34.1` / Mathlib `d13f23b` to Lean `v4.36.0` / Mathlib `fc4f59e`. `PHYSLIB.md` already records that gap as more than a minor toolchain bump. The Riemann files do not make it smaller. `RealTensor` index notation is part of the upstream definition, and that is the API `PHYSLIB.md` marks as blocked on the `v4.34.1` pin.

**Equality with a local component port.** The existing `Unification.Physlib` files restate upstream declarations and prove bridges against those restatements. A port of the scalar formulas for \(\Gamma\) and \(R^ρ{}_{σμν}\), with provenance at `2435b1b`, can be compared with `Geometry.riemann` on the current toolchain, because that comparison is `fderiv`, finite sums, and matrix symmetry. The port does not mention the upstream constant. The step from the port to `CoordinateMetric.riemannComp` is the `gComp` lemma, and that step waits on the require above.

Until one of those two is done, `Geometry.riemann` and `CoordinateMetric.riemannComp` live in different Lean projects. The mathematical identification in section 1 is the theorem those projects would share.

## 3. What could go upstream next

Ricci from the coordinate Riemann that just landed. One file, one contraction, in the split pattern of #2225 and #2259.

`master` has the \((1,3)\) formula, last-pair skew, and the algebraic first Bianchi. It also has the lowered algebraic symmetries, including pair exchange. It does not have Ricci, scalar curvature, the second Bianchi identity, the contracted Bianchi identity, or the Einstein tensor.

The contraction already used here is the one to send:

```text
Ric_{σν} = ∑_ρ R^ρ_{σρν}
```

That is `ricci m b t = ∑ a, riemann m a b a t`. The unmerged draft file `Tensors/Ricci/RicciMetric.lean` on the #2132 head writes the same contraction (`Ric_{σν} = ∑ ρ, R^ρ_{σρν}`). It imports `PhyslibAlpha.Relativity.Metrics.CoordinateMetric` and a `Tensor2` on `Fin n → ℝ`. That is a different API from `GeneralRelativity.CoordinateMetric` on `SpaceTime d`. The draft head is dated 2026-12-02, before the merge. Copying those files forward would reintroduce the stack #2259 replaced.

**Shape.** A new `PhyslibAlpha/Relativity/General/CoordinateMetric/Ricci.lean`, imported from `PhyslibAlpha.lean`. Key definition `ricciComp`, the sum above, plus `ricciComp_const` from `riemannComp_const`, plus symmetry `Ric_{σν} = Ric_{νσ}`. Symmetry can call the landed `covariantRiemann_pair_symm` and the two skew lemmas, so the new proof stays a contraction. The hypothesis is then the one those lemmas already have: a `C²` metric at an interior point of `domain`. Our `ricci_symmetric` is the other route, from `first_bianchi` and `curvature_trace_zero` (\(\sum_a R^a{}_{aij} = 0\)), and it has no separate `C²` assumption because `Scalar d` is smooth. On their side that trace lemma needs Schwarz symmetry of \(∂∂g\), which is `deriv_comm_at` at `ContDiffAt ℝ 2`. Either route is a theorem. The pair-symmetry route is the smaller file, because the long algebraic work is already merged.

**Size.** About 150 lines, beside `CoordinateMetric/Riemann.lean` (225 lines on `master`). The module header there runs about sixty lines, and the lemmas are short because they call `riemannOfConnection`. The mathematics of the contraction, the constant-metric lemma, and symmetry should stay under a hundred, with each proof under the fifty-line split that `AGENTS.md` asks for. A scalar file after it, \(R = \sum_{σν} g^{σν} \mathrm{Ric}_{σν}\), which is our `scalarCurvature`, is about 80 to 100 lines and is a second definition, so the handbook’s one-definition-per-file rule puts it in its own module. Review lengths in `docs/ReviewGuidelines.md`: under 100 lines is an average pull request, 100 to 200 is large and still acceptable, past 200 should be broken up. #2259 itself was labelled `large` (about two thousand added lines across ten modules). The next split should stay in the 150-line band.

The draft’s second Bianchi file is the wrong next split. `General/Bianchi/Basic.lean` on the #2132 head is 999 lines and defines `second_bianchi` for a raw `(g, ginv)` on `Fin n → ℝ`. `Contracted.lean` is 843 lines and defines `contracted_bianchi` and `covDiv_einstein_eq_zero`. Neither file contains the token `sorry`. Neither was compiled for this note. Both sit on the pre-merge API. `LORENTZ_CURVATURE_PLAN.md` already estimates the chart second Bianchi at 300 to 550 lines in our `Scalar` API. That is a later split, after Ricci and the scalar have names in `CoordinateMetric`.

**What the repository asks of that pull request.** From `AGENTS.md`, `AI-POLICY.md`, `docs/ReviewGuidelines.md`, and `docs/ContributionHandbook/` as read on `master`:

The file starts with the Apache header, copyright year 2026, and a human author. `CopyrightAndAuthors.md` says an AI tool is never an author. The copyright goes to the person who ran the agent. Every definition has a docstring. Important lemmas have docstrings. Use `lemma` unless the result is one of the named physics theorems listed under `[PhyslibAlpha]` in `scripts/lint/exemptions/Theorems.txt`. No `sorry`, no `axiom`, no `True` fields. Proofs avoid `change` and `erw`. Module documentation has a title, a one-line summary, then `## i. Overview`, `## ii. Key results`, `## iii. Table of contents`, `## iv. References`, then `## A.` sections listed in the table of contents. Headings do not end with a full stop. The references section cites Wald or Carroll with a `[ref: key]`, and a new PhyslibAlpha-only key goes in `docs/references-physlibAlpha.bib`. Carroll, being open access, is cited with a page anchor, as the merged Riemann files already do. One coherent concept. Import the file from `PhyslibAlpha.lean`. `PhyslibAlpha.md` says agent-written code is run through the `/handbook-alignment` skill before review, and that a code dump of an outside project is not accepted. The human author checks the bibliography by hand (`AI-POLICY.md` §2.1). Reviewers are answered by a human (`AI-POLICY.md` §3.1).

The disclosure line is a commit trailer, not a sentence in the Lean file. `AGENTS.md` requires a sign-off trailer on commits an agent produced, and gives the example `Co-authored-by: Claude Opus 4.8 <no-reply+claude-opus-4-8@anthropic.com>`. The merge commit of #2259 carries trailers of that form for Antigravity, Codebuff, and Claude Opus 4.8. The same file says the pull-request description is written by a human. `AI-POLICY.md` does not fix a required sentence in the description. The #2132 description happens to end with “Created with the help of Google Gemini Neon”.

## 4. What happens to the curvature plan

`Bridges/LORENTZ_CURVATURE_PLAN.md` builds seven stages from `Geometry.riemann` toward \(\nabla^a G_{ab} = 0\). #2259 lands the coordinate formula those stages already take as `riemann`, through the algebraic first Bianchi, which `first_bianchi` already proves by `ring`. None of the seven line estimates shrinks.

**Stage 1**, `second_bianchi_normal`, is the cyclic sum of coordinate partials of `riemann` at a `NormalAt` point. Physlib’s `first_bianchi` field is the algebraic identity, the one this repository already has. The differential identity is not on `master`. The stage stays about 100 lines.

**Stage 2**, `einstein_divergence_zero_of_second_bianchi`, routes the existing `contracted_bianchi_normal` through stage 1. Nothing upstream contracts Bianchi. The stage stays about 70 lines.

**Stage 3**, `curvature_comm_eq_riemann`, is the comparison of a coordinate commutator of `deformation` with `riemann`. Physlib has no `deformation`. The comparison stays a local proof of about 150 lines. The alignment section says that if the argument order of Mathlib [#45069](https://github.com/leanprover-community/mathlib4/pull/45069) differs when it lands, only the comparison statement is re-indexed. That sentence is about the Mathlib operator. This note did not re-open #45069. `LORENTZ_UPSTREAM_STATUS.md`, the same morning, still has that pull request without Ricci and without either Bianchi identity. For the Physlib formula the order is the order in section 1, and the sign is the sign in section 1, so a bridge to `riemannComp` does not permute stage 3.

**Stage 4**, Ricci and the scalar as traces of an endomorphism, stays about 140 lines. `master` has neither trace. The contraction in section 3 is the component half of `ricci_trace_eq`. When a Ricci file with that contraction is on `master` and this library can import it, the component half of stage 4 becomes the index transport of section 2. The endomorphism half stays, because Physlib still has no \(R(X,Y)Z\). `scalar_trace_eq` waits on the scalar file as well.

**Stage 5**, `second_bianchi_coord`, stays the long stage, about 400 lines in the plan (300 to 550). The draft `second_bianchi` is real text on the #2132 head and is not a theorem of `master`. It is also not a theorem about `CoordinateMetric`. Importing it would not discharge stage 5.

**Stage 6**, `div_einstein_coord`, stays about 100 lines, for the same reason. The draft `covDiv_einstein_eq_zero` is the statement stage 6 wants, on the old carrier.

**Stage 7**, `div_einstein_chart`, stays blocked. The landed Christoffel symbol is a function of a `CoordinateMetric` on `SpaceTime d`. The plan’s parameter is a torsion-free metric-compatible connection on Mathlib’s manifold. #2259 does not supply that parameter. This note did not re-open Physlib #968. The status note still has #968 without a curvature tensor, and still has Mathlib’s Levi-Civita connection on a `RiemannianBundle`.

The Jacobson discharge list does not change. `SpacetimeDiffGeom.contracted_bianchi` is still an input until stage 6, and until stage 7 when `div` is not `divTensor`. `HorizonGeometry.R` is still filled from `Geometry.ricci`, not from an upstream Ricci tensor. `Geometry.sign` stays mostly-plus, because `symm_eq_smul_minkowski_of_null_vanish` quantifies over `minkowskiMatrix`. Section 1 says the \((1,3)\) bridge does not need those two matrices to be equal. The null-cone lemma still does.

The alignment section of the plan is the part to rewrite when this note is absorbed. It describes coordinate curvature as local to this tree, with four upstream pieces in front of it, and it marks every upstream claim unverified. The coordinate Christoffel formula, the commutator sign, and the algebraic first Bianchi are now on Physlib `master`, in the correspondence of section 1. Stages 1 through 6 still depend only on `Geometry.lean`. Stage 7 still waits on a connection that is not a `RiemannianBundle`.

## Unverified

- Mathlib #45069, Mathlib #36036, Physlib #968, and the Gouëzel `HasBilinInner` message were not opened again. The record of those is `LORENTZ_UPSTREAM_STATUS.md`.
- The proofs inside `MatrixDeriv.lean`, `Tensors/Reindexing.lean`, and the bibliography diff of #2259 were not read line by line. The declarations cited above were read from the merged sources on `master`.
- Of the 118 files on the #2132 head, the ones not named in section 3 were not opened. That includes Kerr, Schwarzschild curvature, FLRW Christoffel, the linearized files, initial data, and the modified-gravity files. Title search on open pull requests found no third split from #2132. [#2225](https://github.com/leanprover-community/physlib/pull/2225) and [#2259](https://github.com/leanprover-community/physlib/pull/2259) are the merged splits. A search for open pull requests whose titles mention gravity also returns Newtonian self-energy pull requests (#2172, #2173, #2179, #2185, #2186, #2188, #2202, #2243). Their bodies were not read. The titles are interaction energies of mass densities, not coordinate curvature.
- `docs/ContributionHandbook/Scope.md` and the rest of `References.md` after the page-anchor rule were not read in this pass. The requirements in section 3 are from the files that were read.
- Neither repository was compiled. Absence of the token `sorry` in a draft file is not a build.
