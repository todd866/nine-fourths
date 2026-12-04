# Lorentz curvature: upstream status

Checked 4 December 2026, 08:47 UTC. Read-only. Each item below was read from the public GitHub API or from a raw file on `master` or a pull-request head. The `gh` client in this environment had no credentials, so the calls were HTTP GETs of those public resources. Nothing was posted. Nothing was compiled.

Mathlib `master` at the check: [`f32678fb6cd34a4a6cd8eb0f89cab6197b079716`](https://github.com/leanprover-community/mathlib4/commit/f32678fb6cd34a4a6cd8eb0f89cab6197b079716) (committed 2026-12-03T23:22:43Z). Physlib is [`leanprover-community/physlib`](https://github.com/leanprover-community/physlib). This note is about those upstream trees. It does not re-read the pin `d13f23b` in `lean/mathlib/lakefile.toml`.

## Mathlib [#45069](https://github.com/leanprover-community/mathlib4/pull/45069)

Checked 4 December 2026. Title: “feat(Geometry/Manifold): the Riemann curvature of a covariant derivative”. State: open, not draft. `updated_at` 2026-11-28T01:00:05Z. `merged_at` null. Author `korbonits`. Labels: `t-differential-geometry`, `new-contributor`, `LLM-generated`. Head `70142b05090bf9a62aa2551e9d80dbed50793a9d`.

The diff adds `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Curvature.lean`, 166 lines, copyright 2026 Alex Korbonits. `CovariantDerivative.curvature` is the operator \(R(X,Y)Z = \nabla_X\nabla_Y Z - \nabla_Y\nabla_X Z - \nabla_{[X,Y]}Z\) on vector fields, for a `CovariantDerivative` on the tangent bundle of an `IsManifold I 2` manifold over a `NontriviallyNormedField`. The file does not assume `RiemannianBundle`, metric compatibility, or vanishing torsion. The diff contains no `sorry`, no Ricci, and no scalar curvature. The module TODO asks for tensoriality in the third argument, a pointwise tensor, and the first and second Bianchi identities. Those identities are not proved in the diff.

Consequence: stages 4 and 5 stay full local proofs. Stage 3 remains the chart formula for this operator, and the bundle operator is not copied in until the pull request lands.

## Physlib [#968](https://github.com/leanprover-community/physlib/pull/968)

Checked 4 December 2026. Title: “feat(Pseudo-Riemannian/Lorentzian): major refactor / add Lorentzian metric”. State: open, not draft. Created 2026-03-03T11:11:21Z. `updated_at` 2026-12-03T14:10:48Z. `merged_at` null. Author `or4nge19`. Labels: `awaiting-author`, `large`, `review-claimed`. Assignee `apalessandro`. The page reports +2871/−0 across 12 files. The review claim recorded on the page runs until 2026-12-04 13:27 UTC.

The current head, read via `refs/pull/968/head`, defines a fibrewise pseudo-Riemannian metric and a Levi-Civita uniqueness lemma that does not use positivity. `PseudoRiemannian.IsLorentzian` is the class `coindex = 1` at every point, documented as signature `+---` (one positive direction), matching `Lorentz.Vector.minkowskiProduct`, with the mostly-plus convention described as the negative of that metric. `CovariantDerivative.eq_of_isPseudoMetricCompatible_of_torsion_eq_zero` concludes that two torsion-free pseudo-metric connections agree on a vector field differentiable at the point. The head’s `LeviCivita.lean` and `Lorentzian/Defs.lean` contain no `sorry` and no curvature tensor. The declaration summary rendered on the pull request names `PseudoInnerProductSpace`, `IsContMDiffPseudoRiemannianBundle`, `IsLorentzian`, and that uniqueness lemma, and names no Riemann, Ricci, or Bianchi declaration. The other ten files were not read line by line.

On 2 December 2026 `apalessandro` asked for the general mathematics to move to `Physlib/Mathematics/ForMathlib/`, and for `IsLorentzian` (`+---`) to stay on the physics side. [`#3176`](https://github.com/leanprover-community/physlib/pull/3176), cited on the timeline as “Add semi-Riemannian foundations roadmap”, returned 404.

Consequence: stage 7’s connection parameter, if this pull request lands, is `eq_of_isPseudoMetricCompatible_of_torsion_eq_zero`. Stages 4–6 do not shrink. `Geometry.sign` stays mostly-plus; a constructor from `+---` is still outside these stages.

## Mathlib master: Levi-Civita, and indefinite metrics

Checked 4 December 2026 against `f32678fb`.

[`LeviCivita.lean`](https://github.com/leanprover-community/mathlib4/blob/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean) is the Levi-Civita file. `CovariantDerivative.IsLeviCivitaConnection` is a `Prop`-valued structure with fields `isMetricCompatible` and `torsion = 0`, under `FiniteDimensional ℝ E`, on an `IsManifold I 2` manifold whose tangent bundle is a `RiemannianBundle` with an `IsContMDiffRiemannianBundle I 1` metric. `IsLeviCivitaConnection.apply_eq` is the Koszul formula as an identity in the inner product and the Lie bracket. `IsLeviCivitaConnection.uniqueness` recovers the vector through `injective_inner_mdifferentiableAt_vectorField`, which rewrites a zero self-inner product with `inner_self_eq_zero`. The construction’s musical isomorphism is `InnerProductSpace.toDual`. The same directory on master contains `Basic.lean`, `LeviCivita.lean`, `Metric.lean`, and `Torsion.lean`. There is no `Curvature.lean`.

[`RiemannianMetric`](https://github.com/leanprover-community/mathlib4/blob/f32678fb6cd34a4a6cd8eb0f89cab6197b079716/Mathlib/Topology/VectorBundle/Riemannian.lean) has field `pos`: for every base point and every nonzero fibre vector, `0 < inner b v v`. `ContMDiffRiemannianMetric.pos` is the same inequality. A fibre that has a nonzero vector of non-positive square cannot inhabit that field, so a Lorentzian fibre is not a `RiemannianBundle`.

`Geometry/Manifold/Riemannian/` on master is `Basic.lean` and `PathELength.lean`: `IsRiemannianManifold` and path-length distance on a `RiemannianBundle`. That directory does not define a second Levi-Civita connection. `Geometry/Manifold` has no `PseudoRiemannian`, `Lorentzian`, `Curvature`, or exponential-map entry. `LinearAlgebra/BilinearForm/` has no `IndefiniteMetric.lean`. GitHub code search of the repository returned HTTP 401, so a declaration of those names inside an unrelated file was not ruled out. Open pull-request titles for `pseudo`, `indefinite`, and `semi-Riemannian` are pseudo-metric spaces, pseudofunctors, and pseudo-division. None is an indefinite manifold metric.

No file under `Geometry/Manifold` is an exponential map. The open title search for `geodesic` or `exponential` returns [#36036](https://github.com/leanprover-community/mathlib4/pull/36036) and, separately, ordinal, matrix, probability, and Lie-group exponentials. Stage 5’s decision not to assume a normal chart at every point is unchanged.

Consequence: stage 7 cannot take Mathlib’s `leviCivitaConnection` as its parameter. The curvature files keep a supplied connection, and they keep their own Ricci, scalar, and second Bianchi until an upstream file proves them.

## Gouëzel’s `HasBilinInner` proposal

Checked 4 December 2026. The near-link cited for message 619490991, [the mathlib4 topic “The future of pseudo-Riemannian manifolds”](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/The.20future.20of.20pseudo-Riemannian.20manifolds/near/619490991), returned a Zulip shell with no message body (“this view is still loading messages”). `GET /api/v1/messages/619490991` returned a login page. An issue-and-pull-request search of `org:leanprover-community` for `HasBilinInner` returned `total_count` 0. The proposal text was not retrieved. No pull request in that organisation carries the name.

Consequence: stage 7 does not gain a hypothesis from this proposal. Stages 1–6 already do not wait on the name.

## Other pull requests on Ricci, Bianchi, or Lorentzian manifolds

Title searches on 4 December 2026, open pull requests, `in:title`:

| Query | Mathlib | Physlib |
| --- | --- | --- |
| Ricci | 0 | 0 |
| Bianchi | 0 | 0 |
| Lorentzian | 0 | [#968](https://github.com/leanprover-community/physlib/pull/968) only |
| Lorentz or Lorentzian, one query | 0 | [#968](https://github.com/leanprover-community/physlib/pull/968) and [#2252](https://github.com/leanprover-community/physlib/pull/2252) |
| curvature | [#45069](https://github.com/leanprover-community/mathlib4/pull/45069) only | not run as its own open-title query |

[#2252](https://github.com/leanprover-community/physlib/pull/2252), “feat(Relativity): Lorentz.realSpecies and Lorentz.complexSpecies with their standard bases”, is open (`updated_at` 2026-12-01T15:17:20Z, labels `awaiting-author`, `large`). It adds tensor species on existing Lorentz vectors. It is not a Lorentzian manifold.

[#36036](https://github.com/leanprover-community/mathlib4/pull/36036) is open and draft (`updated_at` 2026-11-27T08:09:51Z). The title is “[placeholder PR uniting ongoing work on connections and geodesics]”, so the Ricci/Bianchi/Lorentzian title search does not list it. Its head branch `hm-covder-bundled` has a different `Curvature.lean` from #45069. That file defines `curvatureTensorAux` by the same commutator, leaves Ricci as a comment on `traceCurvature` (“to get Ricci curvature”), and leaves scalar curvature “to the reader”. The file contains nine `sorry`s. It is not on master.

[#2259](https://github.com/leanprover-community/physlib/pull/2259), “feat(PhyslibAlpha): add Riemann tensor for the gravity library Split 2 from 2132”, merged 2026-12-04T07:31:38Z (`jstoobysmith`, merge commit `2435b1b511c49761288d393e342fce50f57a90e2`). It is on Physlib master. `PhyslibAlpha/Relativity/General/CoordinateMetric/Riemann.lean` defines `CoordinateMetric.riemann` on `SpaceTime d` by the Christoffel formula, and proves last-pair skew and the algebraic first Bianchi identity `riemann_first_bianchi` from `christoffel_symm`. `PhyslibAlpha/Relativity/General/Riemann/Basic.lean` packages a covariant `(0,4)` `RiemannTensor` whose `first_bianchi` field is that algebraic identity. The merged diff has no `sorry`, and it has no Ricci, no scalar curvature, and no second Bianchi. [#2132](https://github.com/leanprover-community/physlib/pull/2132), “feat(PhysLibAlpha): Full Gravitation theories formalization”, remains open and draft (`updated_at` 2026-12-02T22:43:02Z, labels `awaiting-author`, `large`, +33183/−35, 118 files). Its title is outside the Ricci/Bianchi/Lorentzian search, and those files were not read.

Consequence: stages 4, 5, and 6 do not shrink. The merged Alpha Riemann is a coordinate tensor with the algebraic first Bianchi identity, on Physlib’s `SpaceTime`, and it is not the bundle operator of stage 3 or the connection parameter of stage 7. Stage 1’s normal-point second Bianchi and stage 5’s chart second Bianchi are still unproved upstream.

## What the plan may now treat as checked

- Stages 1–6 still depend only on `Geometry.lean`. #45069 has not gained Ricci or either Bianchi identity. #968 has not gained a curvature tensor, and its Lorentzian class is still coindex 1 in the `+---` convention.
- Stage 7 stays blocked. Mathlib’s Levi-Civita connection is for a `RiemannianBundle`. #968’s uniqueness lemma is unmerged. `HasBilinInner` was not found as a pull request, and the Zulip message was not read. The Alpha Christoffel symbols landed by #2259 are data of a `CoordinateMetric` on `SpaceTime d`, not a torsion-free metric connection on Mathlib’s manifold supplied to `div_einstein_chart`.
- `RiemannianMetric.pos` excludes both this repository’s mostly-plus frame and Physlib’s `+---`. The frame remark in the plan’s alignment section stands.
