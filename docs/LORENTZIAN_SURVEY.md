# Lorentzian geometry for a Lean 4 library

4 December 2026. Mathlib has a Levi-Civita connection for finite-dimensional Riemannian manifolds, and no pseudo-Riemannian metric. Curvature, the geodesic equation, and the exponential map are absent from master. Physlib has Minkowski space and an open pull request for a nondegenerate metric; it does not have curved Einstein equations on master. This repository already has coordinate curvature and a Jacobson derivation, on one chart, in the opposite time-signature from Physlib.

The least-friction way to get a nondegenerate metric and its Levi-Civita connection into Mathlib is a small pull request that weakens the Riemannian classes, in the shape Sébastien Gouëzel proposed on 27 August 2026, aligned with the review already open on [Physlib #968](https://github.com/leanprover-community/physlib/pull/968). Coordinate curvature, geodesics, and the Einstein equation stay in this repository.

## What was opened

Quotes from Mathlib master are from commit [`f32678fb6cd34a4a6cd8eb0f89cab6197b079716`](https://github.com/leanprover-community/mathlib4/commit/f32678fb6cd34a4a6cd8eb0f89cab6197b079716), fetched the same day. A repository query that morning recorded this commit as the tip of `master`, with committer time 2026-12-03T23:22:43Z. That timestamp was not re-checked. This repository’s Mathlib pin is [`d13f23b723b8a846827a245b89c10fc7d3f11612`](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) (24 September 2026, “chore: bump toolchain to v4.34.1”). `LeviCivita.lean` is present at both SHAs. The two copies are not identical: at `d13f23b` the Koszul proof reads the torsion field as `h.2`; at `f32678fb` it reads `h.torsion`. The module docstring, the `RiemannianBundle` hypothesis, `inner_self_eq_zero`, and `InnerProductSpace.toDual` were compared and match.

Zulip wording is from the public Zulip API (`channels: web-public`) on 4 December 2026. Those message bodies were not fetched a second time. Pull-request states were read from GitHub the same day; [#968](https://github.com/leanprover-community/physlib/pull/968) was fetched again while writing. Nothing was recompiled. Items that were not opened are listed at the end.

## Mathlib

### Covariant derivatives

Covariant derivatives on vector bundles are merged, in [`Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/`](https://github.com/leanprover-community/mathlib4/tree/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative). On `f32678fb` that directory has four files: `Basic.lean`, `Torsion.lean`, `Metric.lean`, `LeviCivita.lean`.

| Pull request | What landed | Author | Closed |
| --- | --- | --- | --- |
| [#36279](https://github.com/leanprover-community/mathlib4/pull/36279) | `CovariantDerivative` on a vector bundle | `PatrickMassot` | 12 March 2026 |
| [#36285](https://github.com/leanprover-community/mathlib4/pull/36285) | torsion | `grunweg` | 18 March 2026 |
| [#36299](https://github.com/leanprover-community/mathlib4/pull/36299) | metric compatibility | `grunweg` | 17 June 2026 |
| [#36845](https://github.com/leanprover-community/mathlib4/pull/36845) | Levi-Civita | `grunweg` | 22 August 2026 |

GitHub’s `merged` flag stays false on Bors landings. The titles are “Merged by Bors”, and the files are on `f32678fb`. `Basic.lean` is copyright 2025 Patrick Massot; the authors line is Patrick Massot, Michael Rothgang, and Heather Macbeth. The base field is any `NontriviallyNormedField`. The bundled map is `CovariantDerivative.toFun : (Π x, V x) → (Π x, TangentSpace I x →L[𝕜] V x)`, documented as the nonstandard order `cov σ x (X x)` for `∇_X σ`. Torsion is stated for that general field and does not mention a metric. Metric compatibility is the inner-product identity `𝓛_X ⟨σ, τ⟩ = ⟨∇_X σ, τ⟩ + ⟨σ, ∇_X τ⟩`.

`Basic.lean` still defers three things, as read on 4 December 2026: dependence on the 1-jet of `σ` at `x` (the file currently proves dependence on the germ), via a planned `CovariantDerivative/Ehresmann.lean`; a locally finite sum, from which `C^k` connections would exist by partition of unity; and the statement that a `C^{k+1}` connection is `C^k`. `Ehresmann.lean` and `Existence.lean` are absent at `f32678fb`. [#34129](https://github.com/leanprover-community/mathlib4/pull/34129) (Ehresmann connections, closed 25 April 2026) and [#36620](https://github.com/leanprover-community/mathlib4/pull/36620) (existence, closed 16 March 2026) did not land. The close comments were not read.

`Metric.lean` defers parallel transport, and an induced connection on `Hom(V, W)` through which `derivMetricTensor` would become the covariant derivative of the metric. [#43020](https://github.com/leanprover-community/mathlib4/pull/43020) (`mpacholski`, opened 21 August 2026, open, not draft) defines `CovariantDerivative.homBundle`. [#43106](https://github.com/leanprover-community/mathlib4/pull/43106) (draft, 25 August 2026) defines a connection Laplacian, the trace of a covariant Hessian. The PR text does not define scalar curvature.

### The Riemannian metric

The metric on master is positive definite. In [`Mathlib/Topology/VectorBundle/Riemannian.lean`](https://github.com/leanprover-community/mathlib4/blob/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/Topology/VectorBundle/Riemannian.lean), copyright 2025 Sébastien Gouëzel:

```lean
structure RiemannianMetric where
  inner (b : B) : E b →L[ℝ] E b →L[ℝ] ℝ
  symm (b : B) (v w : E b) : inner b v w = inner b w v
  pos (b : B) (v : E b) (hv : v ≠ 0) : 0 < inner b v v
  continuousAt (b : B) : ContinuousAt (fun (v : E b) ↦ inner b v v) 0
  isVonNBounded (b : B) : IsVonNBounded ℝ {v : E b | inner b v v < 1}
```

`class RiemannianBundle` holds one `RiemannianMetric`. `pos` requires `0 < inner b v v` for every nonzero `v`, which excludes a Lorentzian metric. The module doc says the inner-product topology on the fibres has to be definitionally equal to the existing one, to avoid diamonds. `continuousAt` and `isVonNBounded` are the fields that force that agreement. Gouëzel described the same infinite-dimensional condition on Zulip on 1 June 2025.

[`Mathlib/Geometry/Manifold/Riemannian/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/Geometry/Manifold/Riemannian/Basic.lean) defines `IsRiemannianManifold`: the path-metric extended distance reproduces the manifold topology. [`PathELength.lean`](https://github.com/leanprover-community/mathlib4/blob/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/Geometry/Manifold/Riemannian/PathELength.lean) defines path length. Its docstring, as read the same day, says the length only needs an enorm and could be renamed when Finsler manifolds are studied. A title search attributed the introducing pull requests to [#26197](https://github.com/leanprover-community/mathlib4/pull/26197), [#26506](https://github.com/leanprover-community/mathlib4/pull/26506), and [#27250](https://github.com/leanprover-community/mathlib4/pull/27250), all `sgouezel`. Those three pages were not re-opened. [#33714](https://github.com/leanprover-community/mathlib4/pull/33714) (`idontgetoutmuch`, opened 7 January 2026, open) is existence of a smooth Riemannian metric by partition of unity. `ExistsRiemannianMetric.lean` is absent on `f32678fb`.

### Levi-Civita

[`LeviCivita.lean`](https://github.com/leanprover-community/mathlib4/blob/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean) is copyright 2025 Michael Rothgang. Authors: Patrick Massot, Michael Rothgang, Heather Macbeth. [#36845](https://github.com/leanprover-community/mathlib4/pull/36845) was merged by Bors on 22 August 2026. Sébastien Gouëzel was the assignee. The introducing commit on this path is `769b0a5ad4`, 22 August 2026. The same file is already in this repository’s pin `d13f23b` (24 September 2026).

The hypotheses on the connection are a real model, `IsManifold I 2 M`, `RiemannianBundle` on the tangent spaces, and `IsContMDiffRiemannianBundle I 1` (the metric is `C¹`). `IsLeviCivitaConnection` also requires `FiniteDimensional ℝ E`. It is a `Prop` with two fields: `isMetricCompatible` and `torsion = 0`.

What the file proves:

- `IsLeviCivitaConnection.apply_eq`, the Koszul formula, for differentiable fields.
- `uniqueness` on those fields.
- `leviCivitaConnection`, built from the Koszul formula and `InnerProductSpace.toDual`.
- Metric compatibility and vanishing torsion for that choice.

On a vector field that is not differentiable at `x`, `leviCivitaAux` is defined to be `0`. Uniqueness is stated under `MDiffAt`. The construction avoids local frames; the module doc says so.

The only “Future PRs” sentence in the file is:

```text
Future PRs will prove smoothness: if `M` is `C^{n+2}` and `g` is `C^{n+1}`, the Levi-Civita
connection is a `C^n` connection.
```

The body of [#36845](https://github.com/leanprover-community/mathlib4/pull/36845) wrote `C^{k+2}` for the manifold. The landed docstring has `C^{n+2}`. Two further comments in the file are not a geometry roadmap. One says `fun_prop` should grow to cover `MDifferentiable` and `ContMDiff`, with a custom discharger for corners, and that the attributes in this file are temporary. The other is a TODO pointing at [lean4#14949](https://github.com/leanprover/lean4/issues/14949), two lemmas that work around unification seeing through type synonyms. There is no `sorry` in the 414-line file at `f32678fb`.

The injectivity lemma that uniqueness uses is `injective_inner_mdifferentiableAt_section`. It rewrites `⟪X₀ - Y₀, X₀ - Y₀⟫ = 0` through `inner_self_eq_zero`. That is positive-definiteness, not an unused side condition. The musical isomorphism in `leviCivitaAuxOfMDiffAt` is `InnerProductSpace.toDual`. A nondegenerate symmetric form has a flat map because the form is nondegenerate (`⟨v, ·⟩ = 0` for all arguments implies `v = 0`), which is a different lemma from `⟨v, v⟩ = 0` implies `v = 0`. The Koszul formula itself is an identity in the pairing and the Lie bracket.

### Curvature, geodesics, the exponential map

On `f32678fb`, code search found no `riemannCurvature`, no `scalarCurvature`, and no `curvature` under `Geometry/Manifold`. `Curvature.lean` is absent. A word scan of the four covariant-derivative files, both Riemannian files, and the four integral-curve files found no `geodesic` and no `curvature`.

[#45069](https://github.com/leanprover-community/mathlib4/pull/45069) (`korbonits`, opened 20 October 2026, open, not draft) adds a Riemann operator `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z` in a new `Curvature.lean`. The file on the PR head, as read that day, is 166 lines, copyright 2026 Alex Korbonits, with no `sorry`, no Ricci, and no scalar curvature. It is an operator on vector fields, for a general `NontriviallyNormedField`, not specialised to Levi-Civita. Its TODO asks for tensoriality in the third argument, a pointwise tensor, and the first and second Bianchi identities. The PR points at `korbonits/ricci-flow-blueprint`. That repository was not read. CI on the PR was not checked.

Geodesics on master mean integral curves of a vector field, not the geodesic equation. [`Mathlib/Geometry/Manifold/IntegralCurve/`](https://github.com/leanprover-community/mathlib4/tree/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/Geometry/Manifold/IntegralCurve) (`Basic.lean`, `ExistUnique.lean`, `Transform.lean`, `UniformTime.lean`) is copyright 2023 Winston Yin. `ExistUnique.lean` imports `Mathlib.Analysis.ODE.PicardLindelof` and proves local existence and uniqueness for a `C¹` vector field in the interior, or on a boundaryless manifold. The TODO there cites Lee, Theorem 9.34, for curves that meet the boundary.

[#36036](https://github.com/leanprover-community/mathlib4/pull/36036) (`grunweg`, opened 3 March 2026, open, draft, title “placeholder PR uniting ongoing work on connections and geodesics”) is a staging branch. On its head, `Geodesics.lean` defines `geodVF` and `isGeodAt` (an integral curve of that field), with no `sorry` and no exponential map in that file. A different `Curvature.lean` on the same head has ten `sorry`s, a comment “Levi-Civita connection to get Ricci curvature”, and a comment “scalar curvature left to the reader”. `ChristoffelSymbols.lean` is on that diff and absent from master. The branch’s unchecked dependency is [#43042](https://github.com/leanprover-community/mathlib4/pull/43042). Older drafts [#26221](https://github.com/leanprover-community/mathlib4/pull/26221) and [#36128](https://github.com/leanprover-community/mathlib4/pull/36128) are still open; their opening text predates the August merge.

The exponential map of a Riemannian manifold was not found. Title search for “exponential map” returned [#37932](https://github.com/leanprover-community/mathlib4/pull/37932) (`idontgetoutmuch`, draft, opened 11 April 2026), the Lie-group exponential `expLie : 𝔤 → G`. The other two hits are the complex exponential and monoid homs. No search was run for a Riemannian exponential under another name.

### Pseudo-Riemannian and Lorentzian material in Mathlib

Code search on 4 December 2026 found no `Lorentzian`, `pseudo-Riemannian`, `pseudoRiemannian`, or `PseudoRiemannian` in mathlib4. The camelCase query `semiRiemannian` returned HTTP 403 and was not retried. Title search for Lorentz, Einstein, Ricci, and “scalar curvature” returned no differential-geometry pull requests.

[#38194](https://github.com/leanprover-community/mathlib4/pull/38194) (`ryanncode`, 18 April 2026 to 10 September 2026, closed, `merged_at` null) proposed `IndefiniteMetric` in `Mathlib/LinearAlgebra/BilinearForm/IndefiniteMetric.lean`: a nondegenerate symmetric bilinear form, explicitly to avoid `InnerProductSpace` and `IsPosSemidef`. The file is absent at `f32678fb`. The label was `t-algebra`, assignee `mattrobball`. The closing comment was not read, so this is not evidence of a geometry-policy refusal.

[#40206](https://github.com/leanprover-community/mathlib4/pull/40206) (a Koszul formula in a separate `Riemannian.lean` under `CovariantDerivative`, closed 8 June 2026) did not land. The Koszul formula that did land is `IsLeviCivitaConnection.apply_eq`.

## Zulip, and who is doing the work

The public maintainer list, read 4 December 2026 from the [README](https://github.com/leanprover-community/mathlib4/blob/master/README.md) and the [maintainers page](https://leanprover-community.github.io/teams/maintainers.html), assigns geometry to Sébastien Gouëzel (`sgouezel`), Heather Macbeth (`hrmacbeth`), Patrick Massot (`patrickmassot`), and Oliver Nash (`ocfnash`). Differential geometry specifically is Michael Rothgang (`grunweg`). [#36845](https://github.com/leanprover-community/mathlib4/pull/36845) carried the label `t-differential-geometry`. No CODEOWNERS file was opened. Nash is credited by Dominic Steinitz on a quotients pull request and does not appear in the Riemannian or pseudo-Riemannian threads that were read.

The people writing the 2025–26 design are Rothgang (the pull-request log and the public status), Gouëzel (the Riemannian API, the review that merged Levi-Civita, and the August 2026 proposal below), Massot (coauthor, the finite-dimensional scope, and the convexity obstruction), and Macbeth (coauthor of the merged file; her 2025–26 review comments on GitHub were not inventoried). On 7 July 2025, in the [#26221 thread](https://leanprover.zulipchat.com/#narrow/channel/144837-PR-reviews/topic/.2326221.20Towards.20geodesics.20and.20the.20Levi-Civita.20connection/near/527040884), Massot said the work was aimed at finite-dimensional manifolds. Rothgang, after looking at Lang, preferred to merge a definition that does not need sprays and to leave infinite-dimensional geodesic flow as a TODO.

Rothgang on 4 November 2025, in [Differential geometry problems for undergrad final project?](https://leanprover.zulipchat.com/#narrow/channel/116395-maths/topic/Differential.20geometry.20problems.20for.20undergrad.20final.20project.3F/near/553550453): Riemannian manifolds and the Levi-Civita connection existed on a branch, the curvature tensor did not, and geodesics were “not far” but a bad first project. On 10 October 2026, still in the #26221 topic, he described [#44711](https://github.com/leanprover-community/mathlib4/pull/44711) (the `mvfderiv` of a `C^{n+1}` map is `C^n`) as an ingredient for the curvature tensor. Whether #44711 has since merged was not checked. A search for “curvature tensor” across web-public channels returned 17 messages. None is a maintainer saying the Riemann tensor had landed.

### The proposal that matters for a nondegenerate metric

[The future of pseudo-Riemannian manifolds](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/The.20future.20of.20pseudo-Riemannian.20manifolds/near/619477960), channel mathlib4, five messages, 27–28 August 2026. Michał Pacholski opened it by observing that `leviCivitaConnection` is stated for `RiemannianBundle`, and that the construction does not use positivity. Gouëzel replied the same day (message 619490991):

> I think a good way forward would be the following: introduce a class `HasBilinInner` (name to be chosen more wisely, probably) saying that a topological real vector space is endowed with a continuous bilinear map which is nondegenerate (or whatever is the right generality for the applications). Register an instance from an inner product space to `HasBilinInner`. Weaken `IsContMDiffRiemannianBundle` to only require that the fibers have `HasBilinInner`, not a full Riemannian structure. The name would have to be changed, for instance to `IsContMDiffPseudoRiemannianBundle`. Build Levi-Civita just assuming that the tangent spaces have `HasBilinInner` with `IsContMDiffSemiRiemannianBundle`. In this way, everything should be transparent for people doing Riemannian manifolds (because Riemannian manifolds would automatically satisfy the weaker assumptions of pseudo-Riemannian manifolds). What do you think @Michael Rothgang, @Patrick Massot, @Heather Macbeth?

The same message uses both “pseudo-Riemannian” and “semi-Riemannian”. Matteo Cipollina pointed at Physlib #968, revised to a fibrewise continuous symmetric nondegenerate form, with `InnerProductSpace` and `IsContMDiffRiemannianBundle` implying the weaker classes. Pacholski said that `PseudoInnerProductSpace` matched `HasBilinInner`, and that he would consider a sesquilinear form over a commutative semiring with a star. Dominic Steinitz (message 619790318): “Pseudo? Certainly O'Neill uses the term Semi-Riemannian. I don't particularly care though.” No later message in the topic. No reply from Rothgang, Massot, or Macbeth appears in it. A reply in another topic was not ruled out.

Pacholski’s “we don't ever use the positivity” and the source disagree in one precise place. The Koszul formula is a pairing identity. The proof that the pairing determines the vector calls `inner_self_eq_zero`, and the map back from the covector is `InnerProductSpace.toDual`. Both are positive-definite API. The port replaces those two lemmas.

The earlier design thread is [(Pseudo) Riemannian metric](https://leanprover.zulipchat.com/#narrow/stream/113488-general/topic/%28Pseudo%29%20Riemannian%20metric/near/514930210), 29 April to 6 August 2025. Cipollina posted PhysLean definitions aimed at PhysLean first, with a constant-index constraint taken from O’Neill. Massot, 9 May 2025 (message 517144135):

> And here for instance it really points out the difference between Riemannian and semi-Riemannian cases. The key is that positive definite bilinear products form a convex set, whereas this isn’t true for other signatures.

That is about existence. `exists_smooth_forall_mem_convex_of_local` applies to positive-definite metrics because they form a convex set. It does not apply to a fixed indefinite signature. He did not say indefinite signature was out of Mathlib. Gouëzel, 1 June 2025, told Cipollina that the two designs agree in finite dimension (pointwise smoothness and nondegeneracy), and that infinite dimension also needs the von Neumann bound so the topologies agree. A `NormedAddCommGroup` instance on `TangentSpace` would fight an inner-product instance.

Other threads, read the same day, that bear on scope and not on the API:

- [Riemannian manifolds](https://leanprover.zulipchat.com/#narrow/stream/144837-PR%20reviews/topic/Riemannian%20manifolds/near/524656474), June–July 2025. Gouëzel’s design for `RiemannianBundle`, which is what master now is. Census of that topic: Gouëzel 32, Rothgang 11, Massot 8, Kevin Buzzard 3.
- [Diff Geom Status](https://leanprover.zulipchat.com/#narrow/channel/113488-general/topic/Diff.20Geom.20Status/near/593508164), 7 May 2026, seven messages, all Dominic Steinitz. He wants Einstein’s equations without index gymnastics, then a solution theory. He reported being told that a principal-bundle definition with no theorems was not acceptable in Mathlib.
- [riemannian geometry](https://leanprover.zulipchat.com/#narrow/stream/116395-maths/topic/riemannian%20geometry/near/186520380), January 2020 and 12 January 2023. Macbeth, in 2023: define the metric as a section of `Hom(TM, Hom(TM, ℝ))`, because tensor products of infinite-dimensional Banach spaces are a poor fit. That is the shape master uses.
- [Non-positive-definite inner product spaces](https://leanprover.zulipchat.com/#narrow/stream/116395-maths/topic/Non-positive-definite%20inner%20product%20spaces/near/224705114), 1–4 February 2021. Eric Wieser, Kevin Buzzard, Jean-Philippe Burelle. A naming discussion for an algebraic form. Buzzard’s suggestion was “space equipped with a symmetric bilinear form.”
- [GR, Yang-Mills, and manifolds](https://leanprover.zulipchat.com/#narrow/stream/395462-Natural%20sciences/topic/GR%2C%20Yang-Mills%2C%20and%20manifolds/near/406713906), December 2023 to February 2024. Winston Yin named Einstein’s equation, and proofs that particular spaces solve it, as a target. Joseph Tooby-Smith said he wanted a physics library depending on Mathlib.

Nobody in the threads that were read says indefinite signature is out of scope. Nobody has merged it. The standing maintainer proposal is Gouëzel’s, and it is unanswered in that topic.

## Physlib

The canonical repository is [leanprover-community/physlib](https://github.com/leanprover-community/physlib), homepage [physlib.io](https://physlib.io). On 4 December 2026 the GitHub API reported `pushed_at` 2026-12-04T05:48:14Z. The README says Physlib was formed by merging PhysLean, formerly HepLean, with Lean-QuantumInfo. `GET` of `HEPLean/HepLean` and `HEPLean/PhysLean` returned this same repository. `leanprover-community/PhysLean` returned 404. The 2024 paper is Joseph Tooby-Smith, “HepLean: Digitalising high energy physics”, [arXiv:2405.08863](https://ar5iv.labs.arxiv.org/html/2405.08863), Comput. Phys. Commun. 308 (2025) 109457. Maintainers named on the README: Léo Lessa, Alex Meiburg, Daniel Morrison, Zhi-Kai Pong, Rodolfo Soldati, Joseph Tooby-Smith (`jstoobysmith`), Winston Yin. The Zulip channel is [Physlib](https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib/) (called PhysLean in the February 2026 archive).

`lakefile.toml` pins Mathlib at `v4.36.0` (toolchain bump in [#2120](https://github.com/leanprover-community/physlib/pull/2120), 20 November 2026). The README badge still said Lean v4.35.0. The library depends on Mathlib’s manifold library for flat space, time, and Lorentz vectors. `Physlib/Mathematics/` has a `ForMathlib/` holding area and no `Geometry/Manifold` of its own. There is no second geometry package in the lakefile.

### What master actually contains

Spacetime on master is flat Minkowski space.

- [`SpaceTime/Basic.lean`](https://github.com/leanprover-community/physlib/blob/master/Physlib/SpaceAndTime/SpaceTime/Basic.lean): `abbrev SpaceTime (d : ℕ := 3) := Lorentz.Vector d`, documented as Minkowski spacetime. A TODO says it should become a structure, to stop casts.
- [`MinkowskiMatrix.lean`](https://github.com/leanprover-community/physlib/blob/master/Physlib/Relativity/MinkowskiMatrix.lean): `minkowskiMatrix` is `diag(1, -1, -1, …)`, via `LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 1) (Fin d)`.
- [`LorentzGroup/Basic.lean`](https://github.com/leanprover-community/physlib/blob/master/Physlib/Relativity/LorentzGroup/Basic.lean): `LorentzGroup d := {Λ | Λ * dual Λ = 1}` with `dual Λ = η Λᵀ η`. A TODO, also on [physlib.io/todo](https://physlib.io/todo), says the Lie-group structure is not yet defined.
- [`LorentzAlgebra/Basic.lean`](https://github.com/leanprover-community/physlib/blob/master/Physlib/Relativity/LorentzAlgebra/Basic.lean): `lorentzAlgebra` is the 1+3 matrix algebra only.
- Lorentz tensors are a `TensorSpecies` for index notation, not tensor fields on a curved manifold. `coMetric` and `contrMetric` are the constant `η`.
- [`Causality/Basic.lean`](https://github.com/leanprover-community/physlib/blob/master/Physlib/Relativity/Causality/Basic.lean) and [`ProperTime.lean`](https://github.com/leanprover-community/physlib/blob/master/Physlib/Relativity/Special/ProperTime.lean): light cones and proper time of Lorentz vectors.
- The Poincaré group is in `PhyslibAlpha`, not in the reviewed library. `Space` and `Time` are Mathlib manifolds (`ChartedSpace` on Euclidean space, and on `ℝ`).
- [`Cosmology/FLRW/Basic.lean`](https://github.com/leanprover-community/physlib/blob/master/Physlib/Cosmology/FLRW/Basic.lean): a scale factor `a : Time → ℝ`, a label `Spherical | Flat | Saddle`, and the first- and second-order Friedmann equations as propositions on functions of time. The second-order docstring says the name “Raychaudhuri” is reserved for geodesic congruences, which this file is not. Einstein–de Sitter is the flat dust solution `a ∝ t^{2/3}`.
- The only `Relativity/General/` file on master is [`PhyslibAlpha/.../Schwarzschild/IncompressibleSphere.lean`](https://github.com/leanprover-community/physlib/blob/master/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean), merged 11 September 2026. The module doc says the interior and exterior `g_tt` and `g_rr` are taken as given and that the field equations are not verified there.

The 2024 paper’s spacetime was `abbrev spaceTime := EuclideanSpace ℝ (Fin 4)`, with the sentence “A Minkowski metric could be added latter, but is not needed here.” Master has replaced that abbreviation. The paper’s short-term list is the two-Higgs-doublet model, Lorentz representations, generalised symmetries, experimental data, and a Lean game. General relativity is not on that list. The long-term sentence is “digitalise the whole of high energy physics.”

The public TODO page’s relativity items, as fetched the same day, are the Lie-group structure, topological properties of the orthochronous group, connectedness of the restricted group, and a twin paradox with non-instantaneous acceleration. A cosmology TODO asks for a proof that the Milne solution is Minkowski space in expanding coordinates, which means that identification is not finished. No TODO sentence says “Einstein equation” or “curved spacetime”. The [scope handbook](https://github.com/leanprover-community/physlib/blob/master/docs/ContributionHandbook/Scope.md) requires “established physics” and does not name general relativity. It does not exclude it.

`Geometry.Manifold` imports in Physlib, from a code search capped at 20 hits, are flat space and time, classical mechanics (including `VectorBundle.Riemannian` from the harmonic oscillator), and `PartitionOfUnity` via `ForMathlib/Cutoff.lean`. Full-text search for `Einstein`, `Christoffel`, `Lorentzian`, and `PseudoRiemannian` returned HTTP 403. Absence of those strings inside file bodies was therefore not established. A recursive tree filter for those names returned only `EinsteinDeSitter.lean` and the Alpha Schwarzschild file.

### The open Lorentzian pull request

[#968](https://github.com/leanprover-community/physlib/pull/968), “feat(Pseudo-Riemannian/Lorentzian): major refactor / add Lorentzian metric”, author `or4nge19`, opened 3 March 2026, updated 3 December 2026, state open. Labels on the page fetched while writing: `awaiting-author`, `large`, `review-claimed`. The diff summary says +2871/−0 across 12 files. The body:

> Replace the bundled metric (index as data, chart smoothness) by fibrewise `PseudoInnerProductSpace`, with Mathlib's Riemannian bundle class weakened to it, with signature constancy as a theorem.

Lorentzian means coindex 1, signature `+---`, matching `minkowskiProduct`. Riemannian means index 0. The body claims metric connections and Levi-Civita uniqueness without positivity, plus Minkowski spacetime and a `C¹` Lorentzian metric on the regular polar chart of every Physlib FLRW model. “Design: Zulip.” The GitHub login `or4nge19` was not tied to a Zulip display name. Cipollina is the person who cited this PR on the Mathlib thread.

The declarations, from the bot summary of commit `b7c29be` (proof bodies are not in that summary, and were not read): `PseudoInnerProductSpace` with an instance from `InnerProductSpace`; `flatL` and `sharpL`; `index` and `coindex`; `IsContMDiffPseudoRiemannianBundle` with an instance from `IsContMDiffRiemannianBundle`; `IsLorentzian` as coindex 1; `eq_of_isPseudoMetricCompatible_of_torsion_eq_zero`. Whether those proofs contain `sorry` was not checked.

On 2 December 2026 `apalessandro` reviewed it and put `awaiting-author` back. The guiding sentence:

> The guiding principle behind this restructuring is that Pseudo-Riemannian manifolds have uses in pure mathematics too, so the general mathematical machinery belongs in Mathlib. The specific Minkowski geometry with signature +--- defines our physical universe, and therefore belongs in Physlib.

The review asks for the general files to move to `Physlib/Mathematics/ForMathlib/`, because [#1710](https://github.com/leanprover-community/physlib/pull/1710) requires material headed to Mathlib to live there, and because `LeviCivita.lean`, `CovariantDerivative.lean`, and `Riemannian/Defs.lean` are imported only by `Physlib.lean`. `IsLorentzian`, which fixes `+---`, would stay on the physics side. A claim by `apalessandro` ran until 13:27 UTC on 4 December 2026. The #968 timeline also says the PR is referenced by [#3176](https://github.com/leanprover-community/physlib/pull/3176), “Add semi-Riemannian foundations roadmap”. That URL returned 404.

Two further gravity pull requests are open and not on master. [#2132](https://github.com/leanprover-community/physlib/pull/2132) (`BishopWolf`, opened 21 November 2026), “Full Gravitation theories formalization”, is the author’s branch, “Created with the help of Google Gemini Neon”. The file list includes Kerr, a Schwarzschild manifold, linearised Einstein, and modified theories. Tooby-Smith, 24 November 2026: the concern from the discussion was integration with the existing library. A reviewer (`thunder-detector`, 26 November) reported numerical disagreements at commit `626ada74` (FLRW torsion scalars, an inverse-tetrad index, an ADM momentum). Those numbers were not re-checked. [#2259](https://github.com/leanprover-community/physlib/pull/2259) (1 December 2026) splits out a coordinate Riemann tensor. Tooby-Smith, 2 December 2026, asked for the existing Lorentz index notation and for dependence on `SpaceTime d`. He did not close it as out of scope.

[Gravitation Theories formalisation](https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib/topic/Gravitation.20Theories.20formalisation/near/642658186), 22 November 2026. Alex Vergara Gil, describing #968: fibrewise `PseudoInnerProductSpace`, Levi-Civita uniqueness without positivity, and “#968 has no curvature tensor, no coordinate connection, no metric matrix, no solution of any field equation.” The Zulip messages API for a plain search of the Physlib channel returned a login page; the messages above came from the web-public API.

## Other provers

No proof-assistant formalisation of the Hawking–Penrose theorems, of the Schwarzschild metric as a solution, of the ADM equations, or of Einstein’s equation `G_{ab} + Λ g_{ab} = 8π T_{ab}` was found in Isabelle/HOL, Rocq, HOL Light, or Lean 3. Nothing below was recompiled. “Present on 4 December 2026” means the AFP theory browser or the git repository served the file.

### Isabelle/HOL

The [AFP physics topic](https://www.isa-afp.org/topics/mathematics/physics/) has no Einstein-equation entry. A sitemap scan the same day found the string “Einstein” only under gyrovector spaces.

- [No Faster-Than-Light Observers](https://www.isa-afp.org/entries/No_FTL_observers.html) (Stannett and Németi, 28 April 2016; journal version JAR 52 (2014), [doi:10.1007/s10817-013-9292-7](https://doi.org/10.1007/s10817-013-9292-7)). Special relativity, first-order logic: no inertial observer travels faster than light.
- [No Faster-Than-Light Observers (GenRel)](https://www.isa-afp.org/entries/No_FTL_observers_Gen_Rel.html) (Stannett, Higgins, Andréka, Madarász, Németi, Székely, 5 March 2023). The same kinematic statement in `GenRel`, “the first-order theory of General Relativity”. The checked theorem is `lemNoFTLGR`: a meeting observer has `sNorm2 v < 1`. The theory list is worldlines, light cones, and an ordered field. There is no metric tensor and no Einstein equation. `AxEField` says the scalar field is Euclidean (nonnegative elements have square roots). It is not the field equation. [The generated proof text](https://www.isa-afp.org/browser_info/current/AFP/No_FTL_observers_Gen_Rel/NoFTLGR.html) was retrieved.
- [Schutz’ axioms for Minkowski spacetime](https://www.isa-afp.org/entries/Schutz_Spacetime.html) (Schmoetten, Palmer, Fleuriot, 27 July 2021). Schutz’s 1997 axiom system and most of the chapter on temporal order. Special relativity, Hilbert-style, not a chart calculus. Paper: [arXiv:2108.10868](https://arxiv.org/abs/2108.10868). The arXiv record says “submitted to JAR”; acceptance was not confirmed. A follow-up is EPTCS 352 (2021), [doi:10.4204/EPTCS.352.13](https://doi.org/10.4204/EPTCS.352.13).
- [GyrovectorSpaces](https://www.isa-afp.org/entries/GyrovectorSpaces.html) (Marić and Markovic, 16 March 2025). Einstein velocity addition as a model of hyperbolic geometry. Special relativity.
- [Smooth Manifolds](https://www.isa-afp.org/entries/Smooth_Manifolds.html) (Immler and Zhan, 22 October 2018) and [Lie Groups and Algebras](https://www.isa-afp.org/entries/Lie_Groups.html) (Schmoetten and Fleuriot, 31 July 2024). Manifolds, partitions of unity, tangent spaces, vector fields. No metric of either signature. The Lie-group paper avoids defining the tangent bundle as a manifold.
- [MHComputation](https://www.isa-afp.org/entries/MHComputation.html) (Stannett, 29 April 2023) proves a halting-problem result for an abstract reachability relation. The abstract says it does not assume general relativity.

Andréka, Madarász, Németi, and Székely, “A logic road from special relativity to general relativity”, Synthese 186 (2012), [doi:10.1007/s11229-011-9914-8](https://doi.org/10.1007/s11229-011-9914-8), is the prose map from `SpecRel` to `GenRel`. The PDF was not opened. It is not a proof-assistant development. The mechanised fragments are the two Isabelle entries above.

### Rocq, HOL Light, Lean 3

Rocq. An arXiv query for Rocq together with manifold, Riemannian, or Lorentzian returned one paper: Gabriella Clemente, Hugo Herbelin, and Carlos Simpson, “Retro-synthetic Riemannian geometry in Rocq I : Taylor series of a metric”, [arXiv:2609.20127](https://arxiv.org/abs/2609.20127), submitted 17 September 2026. The abstract is a synthetic Taylor formula for a Riemannian metric in normal coordinates. It does not mention Lorentzian signature or the Einstein equation. The paper was not opened beyond the abstract. A GitHub repository search found no code. An arXiv query for Coq together with manifold and formalisation returned nothing. GitHub code search returned HTTP 401, so a `.v` file under another name was not ruled out.

HOL Light. John Harrison, “The HOL Light Theory of Euclidean Space”, JAR 50 (2013), [doi:10.1007/s10817-012-9250-9](https://doi.org/10.1007/s10817-012-9250-9), is positive-definite. [jrh13/hol-light](https://github.com/jrh13/hol-light) was pushed 2 December 2026. The `Multivariate/` listing has `vectors.ml`, `metric.ml`, `geom.ml`, `derivatives.ml`, and `clifford.ml`. No filename is relativity, Lorentz, Minkowski, Einstein, or Schwarzschild. `clifford.ml` was not opened. Full-text search of the sources was blocked (HTTP 401).

Lean 3. [mathlib3](https://github.com/leanprover-community/mathlib3) is archived, pinned to Lean 3.51.1. `src/geometry` contains `euclidean` and `manifold` only. The manifold tree has charted spaces, `cont_mdiff`, `mfderiv`, partitions of unity, vector bundles, and a Whitney embedding. There is no Lorentz, curvature, or Einstein module in that directory. `conformal_groupoid.lean` (Yourong Zang, 2021) is conformal local homeomorphisms of a real normed space. Code search inside the repository returned HTTP 401. The sphere eversion (Massot, van Doorn, and Nash, CPP 2023, [doi:10.1145/3573105.3575688](https://doi.org/10.1145/3573105.3575688); [arXiv:2210.07746](https://arxiv.org/abs/2210.07746)) is the local h-principle, completed in Lean 3 on 12 November 2022. The live [repository](https://github.com/leanprover-community/sphere-eversion) is a Lean 4 port on `v4.35.0`. It was not built.

Two Lean 4 repositories turned up in the same searches and were not read, so they are not evidence of a finished formalisation: [Kurokawa-rijio/FieldEquations-Lean](https://github.com/Kurokawa-rijio/FieldEquations-Lean) (created 19 November 2026; the description says a Cartan–Palatini action through a spherically symmetric Einstein–Yang–Mills problem) and [nitromannitol/einstein-relation-lean](https://github.com/nitromannitol/einstein-relation-lean) (a quantitative Einstein relation for diffusions, which is stochastic processes).

## This repository

The coordinate formalisation is [`ontology/formal-mathlib`](../../ontology/formal-mathlib). `lakefile.toml` depends on Mathlib `d13f23b` (24 September 2026). `lean-toolchain` is `leanprover/lean4:v4.34.1`. `LeviCivita.lean` is in that snapshot. The project was not built for this note.

[`Unification/Geometry.lean`](../lean/mathlib/Unification/Geometry.lean) is a coordinate calculus on `ℝᵈ`. The module doc says indices range over a finite chart identified with all of `ℝᵈ`, matrices of smooth functions carry the Christoffel symbols, and `Metric.ofComponents` builds a smooth inverse from a nowhere-zero determinant. The declarations include `gamma`, `riemann`, `ricci`, `scalarCurvature`, and `einsteinTensor`. The doc says the algebraic curvature identities hold in every signature, and that the contracted Bianchi identity and the focusing argument use a Lorentz frame with `g(p) = η` and `∂g(p) = 0`. `NormalAt.metric_at` sets that frame with `sign 0 = -1` and `sign i = 1` otherwise: mostly-plus.

[`Unification/Jacobson.lean`](../lean/mathlib/Unification/Jacobson.lean) defines `minkowskiMatrix` as `diag(-1, 1, …, 1)`. The module doc describes a formalisation of the logical structure of Jacobson’s 1995 argument: the null-cone algebra, and Einstein’s equation

`R - (1/2) (tr_G R) • G + Λ • G = (2π / (ħ η)) • T`

as a conclusion from thermodynamic and geometric structure fields, together with a converse. Those structure fields are hypotheses of the derivation. The imports are matrix and trigonometric modules (`Mathlib.Data.Matrix.Basic`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`). There is no import of `Geometry.Manifold`.

[`turbulence-ninefourths/docs/README.md`](README.md) says the `Whole` / `Unification` / `Speculative` development was checked under Lean v4.34.1 with zero `sorry`. `./verify.sh` was not run for this survey.

Mathlib’s Levi-Civita file says the construction avoids local frames. `Geometry.lean` is that coordinate calculation, on one global chart, and it already has the curvature tensors that are absent from Mathlib master. Its Lorentz frame is mostly-plus. Physlib’s `minkowskiMatrix` is `diag(1, -1, -1, …)`, and #968’s Lorentzian class is `+---`.

## Mathlib’s policy on AI-assisted contributions

The page Mathlib points contributors to is [Use of AI](https://mathlib.org/contribute/index.html#use-of-ai), source [`mathlib-landing` `community/templates/contribute/index.md`](https://github.com/leanprover-community/mathlib-landing/blob/a48ec852fa319fd943283af984349752af63d5e4/community/templates/contribute/index.md) at commit `a48ec852` (Michael Rothgang, 30 November 2026). [`.github/CONTRIBUTING.md`](https://github.com/leanprover-community/mathlib4/blob/master/.github/CONTRIBUTING.md) is a link to that guide. The old URL `leanprover-community.github.io/contribute/index.html` redirects. The pull-request template does not mention AI. There is no commit-trailer rule. The label `LLM-generated` is applied by [`.github/workflows/labels_from_comment.yml`](https://github.com/leanprover-community/mathlib4/blob/master/.github/workflows/labels_from_comment.yml) when a comment line is exactly that string.

The live page was fetched on 4 December 2026. The wording below matches that page. Paragraph breaks follow the markdown source.

> ## Use of AI
>
> Using artificial intelligence tools to generate code is becoming more and more common. While this can be practical, their use also poses ethical, ecological, legal and social concerns. We recognise that there are strong differences in opinion on this topic. That said, while individual action alone will not address these concerns, we ask you to consider the effects of your AI use. When reviewing PRs, we are particularly concerned that the pedagogical value of the reviewers work is wasted if there is not a human contributor actively learning.
>
> Please do not use an LLM when writing comments on Zulip. Don't worry if English is not your native language: this is true for most users; as long as you can be understood, you will be fine. Building community involves human connection; using an LLM to write for you removes this human element. Messages and comments that appear LLM-generated will be deleted, and can lead to suspension.
> This guideline includes GitHub repositories such as [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4). The other repositories in the leanprover-community GitHub organization may have their own rules on LLM use, but we strongly recommend that any LLM-generated text is clearly marked as such, ideally with a 🤖 emoji appearing before any LLM-generated text.
>
> Mathlib intentionally has very high standards (on generality, integration with the remaining library and maintainability, including code style). As of mid-2026, code written by an AI without the supervision of a Lean subject expert fails to meet that bar by a large margin. Members of the review team will summarily close without comment any low quality PR produced using LLMs, especially if the author has made little effort to directly engage in the community in a discussion about its merits before opening the PR.
> If we notice that you open several PRs without putting in this learning effort or without adhering to our community ethical standards, we will suspend (or permanently ban) you both from opening new PRs and from the Zulip chat.
>
> Getting code to mathlib's standards requires understanding and writing Lean code by hand. If you just want to help and not put in the learning effort, making a PR to mathlib is counterproductive: the effort required from the mathlib maintainers is larger than the benefit, because the time used to improve the quality of the code will not result in a better quality in future PRs.
>
> If you use artificial intelligence (such as, by using GitHub's copilot mode, asking an LLM like [ChatGPT](https://chatgpt.com/) or using an agent like [Codex](https://openai.com/codex/), [Claude](https://claude.ai/), [Gemini](https://gemini.google.com/app), or even Lean-dedicated agents like [Aristotle](https://aristotle.harmonic.fun/)), you must explain this in the PR description. Explain which tool(s) you used and how you used it.
> This provides useful context for reviewers: tools make different mistakes than humans, so knowing this makes it easier to spot common errors. If your PR contains a substantial amount of LLM-generated code, add the `LLM-generated` label by adding the comment `LLM-generated`.
>
> It is essential that you understand all the content written by an AI. This includes understanding any design decisions made for the formalization and being able to justify each decision to reviewers without the use of an AI. If you don't, it is likely that the PR actually has negative value to the community.

The page’s own table of contents says the page covers “responsible usage of AI: only certain AI contributions are accepted to mathlib”. The same disclosure sentence and the `LLM-generated` comment are repeated in [how to contribute](https://mathlib.org/contribute/how-to-contribute.html).

The [community guidelines](https://leanprover-community.github.io/community_guidelines.html), fetched the same day, add a moderation ground. The sentence is older than the November reword of the comment rule; it is already in `community_guidelines.md` at commit `27b2ac161e` (18 June 2026):

> actions that can result in suspension or banning from the Lean community Zulip include … significant use of AI without attribution, unrequested posting of "slop" AI-generated code, making unjustified and incorrect claims about AI-generated code, and ignoring moderator guidance.

A second copy, [mathlib.org/community_guidelines.html](https://mathlib.org/community_guidelines.html), was reported the same day to still carry the older comment sentence (“do not use an LLM when writing comments on github or Zulip”). That copy was not re-fetched. The contribute page, which was fetched, already has the 30 November wording: Zulip comments must not be LLM-written; mathlib4 is included; other leanprover-community repositories may differ; mark generated text, ideally with a robot emoji. That reword is [#951](https://github.com/leanprover-community/leanprover-community.github.io/pull/951) (Kim Morrison, merged 29 November 2026), forward-ported onto mathlib.org the next day. [#951](https://github.com/leanprover-community/leanprover-community.github.io/pull/951) says batteries and the Riemann-hypothesis repository already operate under different rules. The discussion was in a private mods channel and was not read.

History of the code rule, from the git history of the contribute page as read the same day. There is no AI section on that page before 27 January 2026.

- [#767](https://github.com/leanprover-community/leanprover-community.github.io/pull/767) (27 January 2026, Rothgang): “please explain” in the PR description, and “vouch for all the code”. The January text also said “we … do not enforce a strict ban.” That sentence is not in the current section.
- [#827](https://github.com/leanprover-community/leanprover-community.github.io/pull/827) (20 April 2026, Etienne Marion): “We do not accept pull requests opened by new contributors where code is LLM-generated.”
- [#840](https://github.com/leanprover-community/leanprover-community.github.io/pull/840) (9 May 2026, Rothgang): that new-contributor ban is removed. The current close-without-comment and suspension language dates from this revision. Disclosure was still “please explain”.
- [#850](https://github.com/leanprover-community/leanprover-community.github.io/pull/850) (27 May 2026, Rothgang): “please explain” becomes “you must explain”; the `LLM-generated` comment is added here; “vouch for all the code” becomes the requirement to justify design decisions without an AI.
- 29–30 November 2026: the comment paragraph only. The code rules are unchanged.

The current section does not define “substantial”, does not set a line limit, and does not say what happens when disclosure is missing and the code is otherwise up to standard. Closing without comment is tied to low quality, “especially” when the author did not discuss the PR first. “Significant use of AI without attribution” is a Zulip suspension ground in the guidelines. The style guide and the review guide do not mention LLMs. Golfing appears in the review guide as ordinary readability advice. The phrase “every line” does not appear. The operative requirement is: understand the design, and justify each decision to reviewers without an AI.

The contribute page also says, in the section on what to contribute, fetched the same day: a standalone repository depending on Mathlib “is also a good fit for projects which would like to move quickly; at the time of writing (mid 2026), mathlib has over 2600 open PRs”. The same page asks whether the material is taught in a mathematics department and whether maintainers can review it. Pseudo-Riemannian geometry meets both tests. Physlib #2132 is a branch of that size, and it is still open.

## Recommendation

Coordinate first on the nondegenerate metric and its Levi-Civita connection. Keep curvature, geodesics, and the Einstein equation in this repository.

Putting a nondegenerate Levi-Civita connection into Mathlib means editing hypotheses that live in Mathlib: `RiemannianBundle`, `IsContMDiffRiemannianBundle`, `inner_self_eq_zero`, and `InnerProductSpace.toDual`. A commit that stays downstream leaves those hypotheses as they are. Gouëzel, who approved #36845, has already written the replacement: a class for a continuous nondegenerate bilinear form, an instance from `InnerProductSpace`, a weakened bundle class that every Riemannian manifold satisfies, and Levi-Civita stated for that class. He asked Rothgang, Massot, and Macbeth on 27 August 2026. They have not answered in that topic. The same API is the body of Physlib #968, under review, with `apalessandro` asking on 2 December 2026 that the general mathematics move to `ForMathlib` because it belongs in Mathlib, and that `IsLorentzian` (`+---`) stay in Physlib.

A second hierarchy, opened while that review is in progress, competes with the API already under review. The downstream library can hold curvature and examples. The class change lands only by editing Mathlib.

The first move is a message on [that topic](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/The.20future.20of.20pseudo-Riemannian.20manifolds/near/619490991), to the four people already named, before a Mathlib pull request. The contribute page asks for a `#mathlib` discussion when fit is unclear. The AI policy says low-quality LLM pull requests that skip the discussion are closed without comment, and Zulip comments are not to be written by an LLM. The message has a short list of decisions that are actually open:

- The name. Gouëzel used `HasBilinInner`, `IsContMDiffPseudoRiemannianBundle`, and `IsContMDiffSemiRiemannianBundle` in one message. Steinitz prefers O’Neill’s “semi-Riemannian”. #968 says pseudo-Riemannian.
- The generality. Gouëzel asked for a real topological vector space and a continuous nondegenerate bilinear form, “or whatever is the right generality”. Pacholski floated sesquilinear forms over a commutative semiring. The merged connection is finite-dimensional and real, which is the scope Massot stated on 7 July 2025. Matching that scope is the small pull request. Sesquilinearity is a larger one.
- Existence stays out. Massot’s sentence of 9 May 2025 is the reason: positive-definite forms are a convex set, and other signatures are not, so the partition-of-unity argument does not transfer. Smoothness stays the future pull request already written in `LeviCivita.lean`.
- The proof change is the injectivity lemma and the musical isomorphism. The Koszul formula can stay.

After that message, the upstreamable diff is the core #968 is being asked to relocate: `PseudoInnerProductSpace` (under whatever name they choose), the instance from `InnerProductSpace`, `IsContMDiffPseudoRiemannianBundle` implied by the Riemannian class, and uniqueness via nondegeneracy. Finite-dimensional, `C²` manifold, `C¹` metric, as in the merged file. If #968’s author makes that split, that split is the Mathlib pull request. If the author stalls, the same core is still the pull request, small enough for Gouëzel and Rothgang to read. The contribute page’s figure of more than 2600 open pull requests, mid-2026, is the reason for the size.

What stays here is [`ontology/formal-mathlib`](../../ontology/formal-mathlib). It already defines Christoffel symbols, the Riemann tensor, Ricci, scalar curvature, and an Einstein tensor, as matrices of smooth functions on `ℝᵈ`, plus the logical skeleton of Jacobson’s argument. Mathlib has none of those. Physlib’s master has none of those. Alex Vergara Gil’s description of #968 on 22 November 2026 says it has no curvature tensor and no solution of a field equation. Extending `Unification/Geometry.lean` is the library for that layer. Mathlib’s Levi-Civita file was written to avoid local frames, so the one-chart calculus stays here, including its mostly-plus frame `diag(-1, 1, …, 1)`. Mathlib’s class stores index and coindex, which is what #968’s declarations do, and leaves the sign to the caller. This repository keeps mostly-plus. Physlib keeps mostly-minus.

`Geometry.lean` does not import `LeviCivita.lean`, even though the pin `d13f23b` contains it. A manifold-level Lorentzian connection in this repository should be a thin layer on `CovariantDerivative` with the nondegenerate pairing, written so that the layer deletes once the Mathlib class exists. That is the “own repository, Mathlib style, upstream later” path for curvature and examples. The class change is the part to coordinate first, because the files it edits are Gouëzel’s and Rothgang’s.

Disclosure goes in the PR description: which tool, and how it was used. A substantial amount of generated code gets a comment whose line is `LLM-generated`. A person has to be able to justify the design to the reviewers without an AI. Physlib #2132 is already the large case: an AI-assisted gravitation branch, numerical disagreements reported by a reviewer, and a maintainer asking for the existing index notation and for dependence on `SpaceTime d`.

## Not confirmed

- Whether `master` has moved past `f32678fb` since the morning of 4 December 2026, and the committer timestamp on that SHA.
- Replies from Rothgang, Massot, or Macbeth to Gouëzel’s proposal outside that one topic.
- The real name behind `or4nge19`, and whether that account is Matteo Cipollina.
- Proof bodies and `sorry` count of Physlib #968. The bot summary lists declarations only.
- The contents of Physlib #3176. The URL returned 404.
- Close comments on Mathlib #38194, #34129, #36620, and #40206.
- `korbonits/ricci-flow-blueprint`, and CI on #45069.
- Whether #44711 merged.
- A repository-wide search for a Riemannian exponential under another name, and the camelCase identifier `semiRiemannian` (the search returned HTTP 403).
- Zulip topics that are not web-public. The plain messages API returned HTTP 401.
- The mathlib.org copy of the community guidelines (reported stale; not re-fetched). The github.io copy and the contribute page were fetched.
- Intermediate diffs of the AI-policy commits #810, #812, and #819. The 20 April and 9 May texts were read.
- Builds. Isabelle, HOL Light, mathlib3, sphere-eversion, Physlib, and this repository’s `./verify.sh` were not run.
- [arXiv:2609.20127](https://arxiv.org/abs/2609.20127) beyond the abstract, and any Rocq or HOL Light relativity theorem whose filename does not say so. GitHub code search returned HTTP 401.
- [FieldEquations-Lean](https://github.com/Kurokawa-rijio/FieldEquations-Lean), unread.
- Full text of Physlib `.lean` files for the strings `Einstein` and `Christoffel`. Code search returned HTTP 403. The tree filter and the files that were opened are what was checked.
- Whether anything in `Physlib/Mathematics/ForMathlib/` has been upstreamed.
- `jstoobysmith/PhyslibStatusReport`, beyond a one-line README.
- `plan.mde` on Mathlib #36128, and the bodies of `Transform.lean` and `UniformTime.lean` beyond a word scan.
