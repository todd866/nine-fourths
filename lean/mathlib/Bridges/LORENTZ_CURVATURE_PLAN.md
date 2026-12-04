# Lorentz curvature

Plan only. No Lean is added here.

The next step after a pseudo-Riemannian metric and its Levi-Civita connection is the curvature that Jacobson’s field argument reads: the Riemann tensor, Ricci, scalar curvature, and the contracted Bianchi identity \(\nabla^a G_{ab} = 0\). A global form of that argument needs those as theorems about one connection. It still has to be given conservation of \(T_{ab}\), the Clausius relation, and a normal frame.

`Unification/PseudoRiemannian/` is not in this tree. `lean/mathlib/lakefile.toml` pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. No `LeviCivita.lean` and no `Riemannian.lean` are present in the worktree. Upstream blobs, pull requests, and Zulip messages were not opened. Each upstream claim below is marked unverified. The local record of those claims is `turbulence-ninefourths/docs/LORENTZIAN_SURVEY.md` (4 December 2026).

`Bridges/PHYSLIB_PR1_PLAN.md` is a port of the Galerkin energy and helicity theorems. It does not define a metric or a connection.

What was read in this tree: `Unification/Jacobson.lean`, `Unification/Geometry.lean`, the survey, `Bridges/PHYSLIB.md` (the relativity rows), `turbulence-ninefourths/docs/JACOBSON.md` (the global-manifold paragraph), and `turbulence-ninefourths/docs/USES.md` §6.1. Nothing was compiled.

## Alignment

One coordinate calculus already exists. These stages extend it. They do not declare a bundle class, a pairing class, or a second Levi-Civita connection.

Four upstream pieces sit in front of that calculus. The curvature files take a connection as data once one of those pieces has supplied it.

**Mathlib’s Riemannian Levi-Civita.** The survey says `IsLeviCivitaConnection` is a proposition with fields `isMetricCompatible` and `torsion = 0`, on a finite-dimensional `RiemannianBundle`, for a \(C^2\) manifold and a \(C^1\) metric. Unverified. The same note says the Koszul formula is a pairing identity, while uniqueness uses `inner_self_eq_zero` and the flat map uses `InnerProductSpace.toDual`. Unverified. `RiemannianMetric.pos` asks for \(0 < \langle v, v \rangle\) on every nonzero vector. Unverified. A fibre whose metric matrix is `minkowskiMatrix` fails that field. That failure is unverified with the source. A curvature theorem whose hypothesis is `RiemannianBundle` then excludes this repository’s Lorentzian frame.

`Geometry.lean` builds `gamma` from `Metric.inv` and coordinate partials `D`. It does not import the bundle connection. Landing of the Riemannian file changes nothing in `Geometry.lean`. Replacing `inner_self_eq_zero` is the metric pull request described in the survey. It is not a curvature edit.

**Mathlib #45069.** The survey says this pull request is open, adds an operator \(R(X,Y)Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X,Y]} Z\) in a new `Curvature.lean`, is about 166 lines, has no `sorry`, no Ricci, and no scalar curvature, and leaves tensoriality and both Bianchi identities as TODOs. Unverified. The operator is for a general covariant derivative, not only Levi-Civita. Unverified. The survey also describes a different `Curvature.lean` on draft #36036, with `sorry`s. Unverified. Curvature here follows #45069’s operator shape and leaves that draft alone.

When #45069 lands, `Unification/Curvature.lean` keeps the coordinate comparison `curvature_comm_eq_riemann` and does not define a second bundle operator. Ricci, the scalar, and \(\nabla^a G_{ab} = 0\) stay in that file for as long as the landed pull request still omits them. If the landed argument order differs, only the comparison statement is re-indexed.

**Physlib #968.** The survey says the pull request is open and contains a fibrewise pseudo-Riemannian metric and a Levi-Civita uniqueness lemma that does not use positivity, and that it has no curvature tensor. Unverified. Names taken from the survey’s bot summary, also unverified: `PseudoInnerProductSpace`, `IsContMDiffPseudoRiemannianBundle`, `IsLorentzian`, `eq_of_isPseudoMetricCompatible_of_torsion_eq_zero`. The survey says `IsLorentzian` is coindex 1 in signature `+---`, and that a review asked for the general files to move to `ForMathlib` while `IsLorentzian` stayed on the physics side. Unverified.

`Curvature.lean` does not import those declarations and does not restate them. When #968 lands, stage 7’s connection parameter is that uniqueness lemma, used from upstream. The identity \(\nabla^a G_{ab} = 0\) has no coindex hypothesis. `Geometry.sign` stays mostly-plus, matching `Jacobson.minkowskiMatrix` (`diag(-1, 1, …, 1)`). A constructor that starts from `+---` changes the frame before calling `symm_eq_smul_minkowski_of_null_vanish`. That frame change is not one of these stages.

**Gouëzel’s `HasBilinInner` proposal.** The survey quotes a Mathlib Zulip message of 27 August 2026 (message 619490991, as cited there): a class for a continuous nondegenerate bilinear form on a real topological vector space, an instance from an inner-product space, a weakened bundle class that every Riemannian manifold satisfies, and Levi-Civita stated for that class. Unverified. The message leaves the name open and says “or whatever is the right generality”. Unverified. No curvature file declares `HasBilinInner`.

When that class lands, stage 7’s hypothesis is the landed Levi-Civita proposition. `scalar_trace_eq` continues to use `Metric.inv`. The inverse metric is already part of `Metric` (`g * inv = 1`). A manifold scalar, written later, reads the form out of the instance. The coordinate theorem does not gain a class field.

`Unification/Geometry.lean` (stages 1 and 2) builds on `Metric`, `riemann`, and `NormalAt`. None of the four upstream landings edit it.

`Unification/Curvature.lean` (stages 3–7) builds on `deformation`, `riemann`, `ricci`, `scalarCurvature`, `einsteinTensor`, and `divTensor`. It builds on a supplied connection only in stage 7. There is no local connection module to import.

## Stages

Line ranges sit next to code that is already in `Geometry.lean`. The block from `sign` through `einstein_divergence_zero` is about 110 lines. `first_bianchi` is a few lines because `ring` closes it. `expansion_transport` is a traced identity of about 40 lines at a normal point. Estimates are for statements, proofs, and the lemmas they need, in the style of that file.

Stage 1 is the only stage that has to be small. Stages 1–6 depend only on declarations in `Geometry.lean`. They do not wait on #45069, #968, or `HasBilinInner`.

### Stage 1. Second Bianchi at a normal point

File: `Unification/Geometry.lean`. About 100 lines (80–140).

`riemann a b c t` is \(\partial_c \Gamma^a{}_{tb} - \partial_t \Gamma^a{}_{cb}\) plus the quadratic terms in `gamma`. `riemann_skew` and `first_bianchi` already hold at every point. `jet_cancellation` is the third-derivative cancellation used to contract, and it never states the cyclic sum.

Terminal theorem: `second_bianchi_normal`. For `n : NormalAt m p` and all indices,

```text
ev p (D u (riemann m a b c t) + D c (riemann m a b t u) + D t (riemann m a b u c)) = 0
```

At a normal point `gamma` vanishes, so the covariant derivative on this tensor is the coordinate partial. The statement uses those partials. It does not multiply by `sign`.

### Stage 2. Contract that identity

File: `Unification/Geometry.lean`. About 70 lines (50–100).

Terminal theorem: `einstein_divergence_zero_of_second_bianchi`. Assume `second_bianchi_normal`. Conclude `einstein_divergence_zero`: at the same point, `ev p (divTensor m (einsteinTensor m) b) = 0`.

The contraction is the step `contracted_bianchi_normal` already performs from `jet_cancellation`. This stage routes that step through `second_bianchi_normal`. `einsteinTensor` stays `ricci - (1/2) * scalarCurvature * g`. The factor \(1/2\) is that coefficient, contracted, together with `sign b * sign b = 1` inside `div_normal`.

`scalar_eq_frame_trace` already identifies `scalarCurvature` at the point with `minkowskiTrace` of the frame components. Stage 2 calls it. It does not reprove it.

### Stage 3. The coordinate operator

File: `Unification/Curvature.lean`. About 150 lines (100–180).

`deformation m k a i` is \((\nabla_{\partial_i} k)^a\). `deformation_commutator` evaluates a traced commutator at a normal point and rewrites it with `riemann`. The identity off that point, on a general component, is not stated.

Define the curvature endomorphism by commuting `deformation` on coordinate fields. Coordinate fields commute, so the Lie-bracket term is zero. Leave `riemann` as the Christoffel formula.

Terminal theorem: `curvature_comm_eq_riemann`. For a coordinate vector field `k` and all indices, with no `NormalAt` hypothesis, the commutator applied to `k` equals \(\sum_b\) `riemann m a b c t` `* k b`, as elements of `Scalar d`.

When #45069 lands, this equality is the chart formula for its operator. The bundle operator is not copied into this file.

### Stage 4. Ricci and the scalar as traces

File: `Unification/Curvature.lean`. About 140 lines (100–180).

`ricci m b t` is \(\sum_a\) `riemann m a b a t`. Define `ricciTrace m Y Z` as the trace of the endomorphism `X ↦ R(X,Y)Z` from stage 3: the sum of the `a`-components of `R(e_a, Y) Z` on the standard basis of `Fin d → ℝ`. `ricci` is the sum of `riemann` components. Those two sums meet in `ricci_trace_eq`, via `curvature_comm_eq_riemann`. `Geometry.lean` does not mention the `FiniteDimensional` class. Positivity is not an ingredient.

Terminal theorem: `scalar_trace_eq`. The `Metric.inv` trace of `ricciTrace` equals `scalarCurvature`. The lemma on the way is `ricci_trace_eq`: `ricciTrace` equals `ricci`. Symmetry `ricci_trace_symm` is `ricci_symmetric` transported along `ricci_trace_eq`.

`scalarCurvature` stays \(\sum_{a,b}\) `inv a b * ricci a b`. Stage 4 does not introduce a pairing class. Nondegeneracy is the existing field `Metric.inverse`.

### Stage 5. Second Bianchi on the whole chart

File: `Unification/Curvature.lean`. About 400 lines (300–550).

`second_bianchi_normal` needs `NormalAt`. A general `Metric` is not normal at every point of the chart it was written in. `flat_normal` is the case where it is. Existence of a normal chart at each point is the exponential map. The survey says that map is absent from Mathlib master. Unverified. It is also absent from this tree. Stage 5 does not assume it.

Terminal theorem: `second_bianchi_coord`. For every `Metric` and all indices, as an equality in `Scalar d`, the cyclic sum of covariant derivatives of `riemann` is zero. No `NormalAt` argument.

This is the long stage. The normal-point proof is short because `gamma_zero` and `dg_zero` delete the quadratic terms. Those terms stay in this proof. `inverse_derivative` and `D_comm` are already proved and should be used rather than re-expanded.

`second_bianchi_normal` should then be the specialisation at `gamma_zero`. Until this stage exists, stage 1 keeps its own proof. After it exists, stage 1’s proof remains as a check that the specialisation agrees, and the two proofs must not be the same `rfl`.

### Stage 6. The contracted identity on the chart

File: `Unification/Curvature.lean`. About 100 lines (70–140).

Terminal theorem: `div_einstein_coord`. For every `Metric` and every index `b`,

```text
divTensor m (einsteinTensor m) b = 0
```

as an element of `Scalar d`. No `NormalAt` argument.

The proof contracts `second_bianchi_coord` and uses `gamma_symm` and `inverse_derivative` for the product rule on `(1/2) * scalarCurvature * g`. `einstein_divergence_zero` is the evaluation of this identity at a normal point, via `div_normal`.

This is \(\nabla^a G_{ab} = 0\) for the coordinate divergence `divTensor` and the coordinate Einstein tensor. It is the theorem a one-chart region can cite.

### Stage 7. The same identity for a supplied connection

File: `Unification/Curvature.lean`, added only when a connection parameter exists. About 300 lines (200–400). Blocked today: `Unification/PseudoRiemannian/` is absent, and the curvature file must not construct Levi-Civita to unblock itself.

The parameter is a torsion-free, metric-compatible covariant derivative on the tangent spaces of a manifold, valued in a nondegenerate symmetric form. That pair of properties is what upstream uniqueness is for. The stage accepts the pair. It does not prove uniqueness again.

Terminal theorem: `div_einstein_chart`. In a chart, the manifold divergence of the Einstein tensor has components equal to `divTensor` of `einsteinTensor`, and those components are zero by `div_einstein_coord`.

The manifold type is Mathlib’s manifold, not `Vec d`. On `Vec d` the two divergences can be made definitionally equal, and the comparison becomes `rfl`. That is the wrong type for this theorem. `flatRegion` stays the coordinate witness it already is.

When `HasBilinInner` has landed, the parameter’s type is the landed Levi-Civita proposition. Unverified until the file is in the pin. When only #968 has landed, the parameter is the upstream uniqueness lemma. Unverified. When #45069 has landed, `R(X,Y)Z` in this theorem is the upstream operator, and stage 3 is the chart computation. Ricci and the scalar are still stage 4 if the upstream file still has neither.

## Jacobson inputs

Names are the declarations in `Unification/Jacobson.lean`. `Geometry.lean` already builds a `SpacetimeHorizonField` in `Pencils.toHorizonField` and passes it to `jacobson_einstein_equation` inside `einstein_of_coordinate_pencils`. These stages do not edit `Jacobson.lean`. They change which fields a later constructor can fill by proof.

### Discharged

`SpacetimeDiffGeom.contracted_bianchi`. This is the field `bianchi_determines_scalar` rewrites. Stage 6 proves the coordinate form `div_einstein_coord`. Stage 7 proves that an abstract `div` agrees with `divTensor` in the chart, and that `extDeriv` on the scalar curvature agrees with `D`. Those two comparisons are what `Region.div_in_frame` and `Region.dtrace_in_frame` currently assume. With them, `region_contracted_bianchi` becomes a corollary of `div_einstein_coord` and `scalar_eq_frame_trace`, and `Region.toDiffGeom` fills `contracted_bianchi` from that corollary. Until stage 7, `div_in_frame` and `dtrace_in_frame` stay assumptions, and so does the Jacobson field.

`HorizonGeometry.R` and `SpacetimeDiffGeom.R`, as independent tensors. Stage 4 computes them: the field `R` is `ricci` of the metric, and the pointwise matrix is `atPoint` of that tensor, which is `Frames.R`. A constructor stops taking an arbitrary matrix. `SpacetimeHorizonField.horizon_R` stays a compatibility goal between those two readings. In `Pencils.toHorizonField` that goal is `rfl`, because `Pencils.horizon` sets `R := s.R x`. A later constructor that builds the two readings by the same equation may use `rfl` for this goal only. It must not treat that `rfl` as the proof of `contracted_bianchi`.

`HorizonGeometry.R_symm`. Already filled for coordinate pencils by `ricci_at_symmetric`, from `ricci_symmetric`. Stage 4’s `ricci_trace_symm` is the same fact for `ricciTrace`. The global constructor uses that lemma. It does not take symmetry of Ricci as an extra hypothesis.

### Stay inputs

Curvature does not prove these. A global theorem takes them as hypotheses, as `jacobson_einstein_equation` does today.

On `HorizonGeometry`: `T`, `T_symm`, `η`, `η_pos`, `ħ`, `ħ_pos`, `κ`, `κ_pos`, `c`, `c_pos`, `deltaQ`, `deltaA`, `TU`, `heat_flux`, `unruh_temp`, `raychaudhuri_area`.

`raychaudhuri_area` consumes \(k^a k^b R_{ab}\). `raychaudhuri_focusing` already proves the focusing identity at a point from an `Equilibrium` pencil. The pencil is a separate hypothesis (`Pencils.generators`). These stages define the quadratic form. They do not produce the pencil. `USES.md` §6.1 and the global paragraph of `JACOBSON.md` put the geodesic congruence with the exponential map. That work is outside this plan.

On `HorizonThermo`: `clausius`.

On `SpacetimeDiffGeom`: `T`, `div`, `extDeriv`, `div_T_eq_zero`, `div_scalar_metric`, `connected_const`.

`div` and `extDeriv` stay data. Stage 7 proves a property of whatever operators the caller supplies. It does not choose them by setting `div := divTensor`, which would make the chart comparison definitional.

`div_T_eq_zero` is stress-energy conservation. `Region.conserved` is the same hypothesis under the geometry name. Bianchi gives the divergence of \(G_{ab}\). The derivation uses the divergence of \(T_{ab}\) as an input, which is how `bianchi_determines_scalar` fixes \(\Lambda\).

`div_scalar_metric` is \(\nabla^a (f g_{ab}) = \nabla_b f\) for `scalarMetricField`, whose matrix is `minkowskiMatrix`, not the varying `Metric.g`. That is metric compatibility in the normal frame. It belongs to the Levi-Civita layer. `flatRegion` proves it for the constant frame by a direct trace computation. These stages do not generalise that proof.

`connected_const` is the statement that a scalar with vanishing differential is constant. `bianchi_determines_scalar` uses it to produce \(\Lambda\). Connectedness of a manifold is ordinary differential topology. It is not a curvature identity.

On `SpacetimeHorizonField`: `η`, `η_pos`, `ħ`, `ħ_pos`, `c`, `c_pos`, `horizon`, `horizon_T`, `horizon_η`, `horizon_ħ`, `horizon_c`, and `horizon_R` as the compatibility goal above.

The scalar hypotheses of the theorems stay: `hd : 3 ≤ d` on `jacobson_pointwise`, `jacobson_einstein_equation`, and `clausius_iff_einstein`, and the pointwise Clausius hypothesis `hClausius` on `jacobson_einstein_equation`. The null-cone theorem `symm_eq_smul_minkowski_of_null_vanish` stays the algebraic input. Curvature never calls it.

## What the global argument needs from these tensors

`einstein_of_coordinate_pencils` is global in the weak sense that the base type `M` is arbitrary, and local in the sense that each point carries its own `Metric` and a `NormalAt` origin. The Bianchi step is `contracted_bianchi_normal` at that origin, pushed across `div_in_frame` and `dtrace_in_frame`.

A version that does not put \(\nabla^a G_{ab} = 0\) on the structure needs four facts from this plan, and nothing else from curvature.

1. Ricci as a tensor, symmetric, so that \(\alpha T - \mathrm{Ric}\) is a symmetric bilinear form on each tangent space. Stage 4. The null-cone lemma then returns the multiple of `minkowskiMatrix`, which is `jacobson_pointwise`. The lemma requires the frame components to be `minkowskiMatrix`, mostly-plus. `NormalAt.metric_at` is that frame. Supplying the frame at every point is not a theorem of this plan.

2. The scalar \(g^{ab} R_{ab}\), so the Einstein tensor in `jacobson_einstein_equation` is `ricci - (1/2) * scalar * g`. Stage 4, plus `scalar_eq_frame_trace` so the scalar matches `minkowskiTrace` in the frame where the equation is written.

3. \(\nabla^a G_{ab} = 0\), so `contracted_bianchi` is a proof. Stage 6 on a chart. Stage 7 when `div` is not the coordinate formula.

4. The number \(k^a k^b R_{ab}\) at each point, which `raychaudhuri_area` multiplies by the pencil weight `c`. The stages provide the number. `Equilibrium` provides the identification with \(\delta A\).

The cosmological constant is still the constant from `connected_const`. The coupling is still `couplingConstant`, rewritten as `8 * Real.pi * newtonG` by `couplingConstant_eq_eight_pi_newtonG`. Neither depends on a manifold.

## Hollowness

Each stage fails the test if its terminal theorem is `rfl`, or if a new structure field is the statement being proved.

**Stage 1.** `NormalAt` keeps the two fields `metric_at` and `dg_zero`. It does not gain a Bianchi field. `second_bianchi_normal` is a theorem. On `flatMetric` the Christoffel symbols are constant, so each `D` is zero before the cyclic sum is formed. The statement for a general `NormalAt` stays the cyclic sum. A proof that only unfolds `flat_normal` is the wrong theorem.

**Stage 2.** The hypotheses are `second_bianchi_normal` and `NormalAt`. The conclusion is the divergence identity. `einsteinTensor` is not redefined. `divTensor` stays the formula for an arbitrary tensor `A`. The theorem specialises `A` to `einsteinTensor`. `contracted_bianchi_normal` may remain as a lemma. It must not be the definition of `second_bianchi_normal`.

**Stage 3.** The endomorphism is the commutator of `deformation`. `riemann` stays the formula in `gamma`. `curvature_comm_eq_riemann` expands one into the other. If the proof is `rfl`, the two definitions were the same definition and the stage is empty. `deformation_commutator` stays the traced normal-point corollary.

**Stage 4.** `ricciTrace` is a trace of an endomorphism. `ricci` stays a sum of `riemann` components. `ricci_trace_eq` is the comparison. Defining `ricciTrace` as that sum makes the comparison `rfl` and fails the test. `scalar_trace_eq` likewise compares two traces. It does not define `scalarCurvature` to be the Einstein contraction \(g^{ab} G_{ab}\) plus a term arranged so that the divergence vanishes.

**Stage 5.** The statement has no `NormalAt` hypothesis and no extra structure. A proof that begins by assuming a normal chart at the point is stage 1, not stage 5. `Metric` does not gain a field `normal` or a field `second_bianchi`.

**Stage 6.** `div_einstein_coord` quantifies over every `Metric`. `Region` does not gain a field whose type is this identity. Filling `SpacetimeDiffGeom.contracted_bianchi` by setting it equal to `div_einstein_coord` without the chart comparison is stage 7’s job. Doing it by `rfl` means `div` was defined as `divTensor`.

**Stage 7.** The connection parameter carries torsion-freeness and metric compatibility. It does not carry `div_einstein_chart`. The manifold is not `Vec d`. `div_in_frame` is not left in place as a field that restates the theorem. `Pencils.toHorizonField`’s `horizon_R := rfl` is not reused as the pattern for `contracted_bianchi`.

`flatMetric` makes every curvature tensor zero, so it does not exercise the cyclic sum. `WaveMemory`’s plane wave has nonzero Riemann and zero Ricci (`pp_wave_vacuum`). It separates those two tensors. It does not provide a nonzero scalar. No metric with a nonzero scalar curvature is in the tree. The proofs have to be the general ones. A later example is welcome. It is not a stage of this plan.

## Assumptions

- The survey’s account of Mathlib master, #45069, #968, and the 27 August 2026 Zulip message is accurate. None of those sources were opened for this note. If #45069 has since gained Ricci or a Bianchi identity, stage 4 and stage 5 shrink to comparison theorems and drop the local proofs of those identities.
- `#968` still has no curvature, and its Lorentzian signature is still mostly-minus. If either is wrong, the frame remark in the alignment section is the part to rewrite. The identity \(\nabla^a G_{ab} = 0\) is unchanged.
- `HasBilinInner` is still a proposal. The curvature file does not wait on the name.
- Stage 5’s length is the uncertain estimate. The 110-line normal-frame block is the lower bound for the bookkeeping, not for the quadratic terms. If a coordinate proof of `second_bianchi_coord` comes out far above 550 lines, the stage still ends at that theorem. It should not be split into a second curvature operator.
- Stage 7 stays blocked until some upstream or local module exports a torsion-free metric-compatible connection that is not `RiemannianBundle`. This plan does not choose which of #968 and `HasBilinInner` arrives first, and it does not add `Unification/PseudoRiemannian/` to force the question.
- `Jacobson.lean` is left unchanged. Discharge means a constructor may fill the named fields from the new theorems.
- Normal coordinates, the exponential map, and equilibrium null congruences stay out. `Frames.normal` and `Pencils.generators` remain hypotheses of the global Jacobson theorem.
