# Plan: an S³ closure barrier

Status: plan only. Nothing here is a new theorem. The binary no-go is
`Unification.S3ClosureGeneral.s3_no_closure_general'` (Lean, named inputs) with text
`S3_NONCOMPACT_PROOF.md`. The compact-type special case is
`Unification.S3Closure.s3_no_compact_closure'`. The Euclidean ternary no-go is text
`TERNARY_S3.md` plus `Unification.TernaryS3.ternary_no_euclidean_closure`, with the A₄
classification as a named input. None of this is refereed.

**Verdict.** Packaged as a statement about approximation schemes, the no-go is already a
theorem, and it is the right theorem: on S³ there is no SO(4)-equivariant, L²-faithful,
asymptotically bracket-consistent sequence of finite-dimensional Lie algebras. Packaged as a
barrier to proofs of global regularity for 3D Euler or Navier–Stokes, it is vacuous. The
proofs people actually write never supply the hypothesis the no-go refutes. Galerkin
truncation, energy methods, mild solutions, and continuation criteria all sit outside the
class. The class is occupied on S², by Hoppe–Zeitlin, and that occupant is a geometric
discretisation, not a regularity proof. Emptiness on S³ kills the same discretisation. It
does not touch the regularity problem.

Do not write the regularity sentence in a paper. Do not weaken `IsLieBracket` or
SO(4)-equivariance to drag Galerkin into the class: the no-go then stops applying, and the
class is nonempty because Galerkin schemes exist. The useful outcome is the negative one
recorded below.

**Words.** "2D" and "3D" name the record domain, as in `MATRIX_S3.md`: the manifold on which
the field is written. Here that manifold is the round S³. In this note the PDE is the
incompressible Euler equation on that manifold, and Navier–Stokes is the same equation plus
viscosity. The record language and the PDE language are the same sphere.

---

## 1. The statement

### 1.1. The closure the method has to hand over

Fix the SO(4)-finite divergence-free vector fields as the carrier. In Lean that carrier is
the `X` of an `S3RecordModel G X`: the types span `X` (`RecordModel.spans`), they are the
types `|a − b| = 1` (`S3RecordModel.finrank_type`, `type_eq_bot`), and the bracket is
`RecordModel.brX`. The smooth Fréchet Lie algebra `SVect(S³)` is the text object; the Lean
object is its finite-type part. L² convergence is required on that part, one fixed field at
a time, which is the text hypothesis.

A **structure-preserving finite closure** is an inhabitant of

```text
GeneralClosure (M.toRecordModel) g
```

(`S3ClosureGeneral.lean`). The fields are the text hypotheses 0–4 of
`S3_NONCOMPACT_PROOF.md` §0, and they are all required:

| Field | What it forces |
| --- | --- |
| `br`, `lie : IsLieBracket` | Each `g_N` is a Lie algebra: alternating and Jacobi (`IsLieBracket.alt`, `IsLieBracket.jacobi`). |
| `act`, `act_aut` | SO(4) acts by Lie automorphisms. |
| `act_isometry` | The action preserves the inner product on `g_N`. This is hypothesis 0. Ad-invariance is not a field. |
| `p`, `equivariant`, `surjective` | Linear maps `p_N : X → g_N`, SO(4)-equivariant, onto. |
| `bracket_consistent` | `‖p_N[f, f'] − [p_N f, p_N f']‖ → 0` for each fixed pair. One bracket word. |
| `converges` | `‖p_N f‖ → ‖f‖` for each fixed `f`. |

The text allows a weakening of `act_isometry` to `sup_{N,k} ‖ρ_N(k)‖_op < ∞`
(`S3_NONCOMPACT_PROOF.md` §0.1). That weakening is not a Lean structure. A Lean statement
wraps the isometric case only.

### 1.2. The scheme, as an object

A closure is kinematic. A regularity argument that factors through closures is a closure
plus a limit of ODEs. Write it as one object so the barrier is a theorem about an empty
type.

**Definition.** A **closure-factoring scheme** for incompressible Euler on S³ is:

1. An `S3RecordModel` carried by the SO(4)-finite divergence-free fields, with their Lie
   bracket and L² inner product.
2. A `GeneralClosure` `F` of that model.
3. `LeviExcludes` for `F` (discharged as in §1.3, not invented by the dynamics).
4. Dynamics, which the emptiness proof never reads:
   - On each `g_N`, with the inner product of `F`, the Euler–Poincaré equation
     `⟨ξ', η⟩_N = ⟨ξ, br_N(ξ, η)⟩_N` for all `η` has a global solution
     `Φ_N(t, ξ)` for every initial `ξ` and all `t ∈ ℝ`.
   - There is a reconstruction `ι_N` from `g_N` into divergence-free fields such that,
     for every smooth divergence-free `u₀`, if `u` is the maximal smooth Euler solution
     starting at `u₀`, then `ι_N(Φ_N(t, p_N u₀))` converges to `u(t)` in `H^s`,
     `s > 5/2`, for each `t` in the existence interval.
   - The convergence is uniform on compact time intervals in a norm that feeds a
     continuation criterion (Beale–Kato–Majda, or an `H^s` bound with `s > 5/2`), and
     the argument concludes that the maximal time is infinite.

Clause 4 is what "whose solutions converge to the PDE solution" means. It is part of the
definition of the scheme and no part of the proof that no scheme exists. Finite-dimensional
Euler–Poincaré flows need not be global once the metric fails to be ad-invariant; that
question is unreachable, because clause 2 is already impossible.

A **proof factors through structure-preserving finite closures** when a formalisation of
the proof contains a closure-factoring scheme. Proofs that never build `(g_N, br_N, p_N)`
do not factor through closures, whatever else they do with the continuum Lie bracket.

The ternary analogue, for a Nambu formulation on functions rather than for Euler on
`SVect`, replaces clauses 2–3 by a `TernaryClosure` and an `A4Classification` of each
`br_N`. Section 2.4 records it. It is not the Euler scheme.

### 1.3. Which hypothesis the method supplies

`s3_no_closure_general'` has five inputs:

```text
(M : S3RecordModel G X)
(hM : MultiplicityOne M.toRecordModel)
(hK : KillingPairing M)
(F : GeneralClosure M.toRecordModel g)
(hX : LeviExcludes M F)
: False
```

The method supplies `F`, and nothing else on this list.

- `MultiplicityOne` is a fact about the record alone: the types are independent and every
  invariant subspace is the sum of the types it meets. Text (I1) in
  `S3_NONCOMPACT_PROOF.md` §1 (Peter–Weyl, Clebsch–Gordan, Hodge; curl spectrum checked
  against Ikeda–Taniguchi 1978 and Bär 2019). It is not proved in Lean.
- `KillingPairing` is a fact about the record alone. `killing` is the left-invariant frame
  word on the type `(0,1)`. `cross` is a nonzero Killing component of some bracket of two
  fields of type `(8,7)` (Lean labels `(0,2)` and `(16,14)`). The scalar
  `kappa 8 1 7 = -1/8` is proved (`kappa_eight_one_seven`, `kappa_eight_one_seven_ne_zero`).
  The passage from that scalar to `KillingPairing.cross` is text §5, not a Lean theorem.
- `LeviExcludes` says that for each `N` the type `(16,14)` does not embed
  `G`-equivariantly into `g_N / rad g_N`. The method does not postulate this as an extra
  analytic assumption. In the text it holds for every `GeneralClosure` of this record:
  the Levi quotient is semisimple of dimension at most `248` (Killing–Cartan, text §3,
  packaged as `LeviInput.classified`), and `248 < 255 = dimT highType`
  (`levi_bound_lt_dimT_highType`), so `LeviInput.toLeviExcludes`. In Lean there is no
  lemma `GeneralClosure → LeviExcludes`. The classification is a named input the caller
  must still hand over. `LeviExcludes.of_finrank_lt` is the narrow form: any family whose
  Levi quotients have dimension `< 255` is excluded, solvable algebras included.
- `s3_no_closure_general` is the same theorem with `LeviInput` in place of `LeviExcludes`,
  via `toLeviExcludes`.

Discharge, in order:

1. The method claims an inhabitant `F` of `GeneralClosure`.
2. The record contributes `MultiplicityOne` and `KillingPairing`, or the argument stops.
   Both are open as Lean proofs.
3. Killing–Cartan contributes `LeviInput` for that same `F`, hence `LeviExcludes`. Refuse
   the classification and the Lean theorem does not apply. There is no escape inside the
   classification: a semisimple quotient that did contain the 255-dimensional type would
   sit outside `LeviInput`, and the text says no such real Lie algebra has the SO(4)
   content the record allows (`S3_NONCOMPACT_PROOF.md` §3).
4. `s3_no_closure_general'` returns `False`.

So the hypothesis class

```text
{ F : GeneralClosure M g | LeviExcludes M F }
```

is empty whenever `M` satisfies `MultiplicityOne` and `KillingPairing`. A
closure-factoring scheme is an element of that class plus dynamic data. The projection
onto `F` has empty image, so the set of schemes is empty.

That is vacuity of the hypothesis class, in the strict sense: the argument needs an
inhabitant of an empty type, and it needs it before any estimate on the ODE is used. The
dynamic clause can be `True`, `False`, or a precise convergence statement; the scheme type
is empty in every case. This is stronger than "the finite models blow up", and it says
less about Euler. There is no sequence whose blowup could be transferred to the PDE,
because there is no sequence.

The existing proof, which a wrapper must call and not rewrite: `high_mem_radical` puts the
`(8,7)` type in the radical for every `N`; `KillingPairing.cross` and `eventually_kN_le`
put a nonzero copy of the Killing type inside that radical for all large `N`;
`KillingPairing.killing` puts the Killing type inside the span of its own brackets;
`eq_bot_of_le_radicalSub` says a solvable ideal contains no nonzero subspace equal to the
span of its own brackets.

### 1.4. Compact type is a second empty class, not a subtype in Lean

A compact-type scheme supplies a `CompactClosure` (`S3Closure/Skeleton.lean`):
ad-invariant positive bracket (`IsCompactTypeBracket`), equivariance, surjectivity,
consistency on every Lie word, L² convergence. It has no `act_isometry` field.
`s3_no_compact_closure'` takes `ExcludesType` at `(16,14)`; `KillingCartanInput.toExcludesType`
discharges that from the compact-type classification. `CompactClosure` is not defined as
a special case of `GeneralClosure`. Do not invent the coercion in the barrier file. State
two wrappers if both are wanted. The general wrapper is the one that matches the text
no-go used here. The compact wrapper is weaker as a barrier: full word consistency is a
harder demand on the method, so ruling it out rules out fewer schemes. One bracket word
is the hypothesis the general theorem actually consumes.

---

## 2. Scope

### 2.1. S³ only

The argument uses the SO(4) content of `SVect(S³)`: types `V_{a,b}` with `|a − b| = 1`,
each once; dimension `(2a+1)(2b+1)`; the type `(8,7)` of dimension 255 against the
Killing–Cartan cap 248; and a Killing `su(2)` inside the algebra, which exists because
S³ is a group. None of these is a fact about `T³` or `ℝ³`.

The Clay problem, as stated by Fefferman, is Navier–Stokes on `ℝ³` or on `T³` with
periodic boundary conditions. A barrier on S³ does not move that problem. Of its four statements, (C) and (D), with force, are proved in Lean
and only the unforced (A) and (B) stay open; OpenAI has also proved finite-time blowup for unforced Euler on `ℝ³`
(docs/EXTERNAL_RESULTS.md). Euler on a compact 3-manifold was called a known open variant when this note was written,
and that has not been re-checked; this note does not claim it, and does not
claim that S³ Euler is settled. The no-go never mentions a time derivative.

What fails if one tries to copy the proof:

- On `T³` the symmetry used by Fourier analysis is the torus, not SO(4). There is no
  `(8,7)` type and no 248 cap. `ClosureRigidity.lean`'s header records a different
  obstruction already on `T²`: a connected torus acting by automorphisms on a compact
  simple ideal fixes a Cartan, while mean-zero functions have no translation-fixed
  vector. Zeitlin's torus model keeps only a discrete symmetry. `T³` is open, and this
  plan does not close it.
- On `ℝ³` there is no compact group playing the role of SO(4), and L² faithfulness on
  Schwartz-class fields is a different analytic hypothesis. The proof does not start.

`MATRIX_S3.md` §5 records the further open copies (odd spheres, full `Vect`). They are
out of this plan for the same reason: the barrier cannot be wider than the no-go.

### 2.2. Euler, and where viscosity would have to enter

The no-go is about the Lie algebra of divergence-free fields. Incompressible Euler is the
Euler–Poincaré equation of the L² metric on that algebra. The scheme of §1.2 is an Euler
scheme.

Navier–Stokes adds `ν PΔ`, a linear, negative, SO(4)-equivariant operator. It is not a
field of `GeneralClosure`. A closure-factoring scheme for Navier–Stokes would be a
closure-factoring scheme for the bilinear term, plus maps `L_N : g_N → g_N` with
`‖p_N(PΔ u) − L_N(p_N u)‖ → 0`, and the ODE `ξ' = ν L_N ξ + B_N(ξ, ξ)`. The linear maps
are extra fields on a structure whose `GeneralClosure` component is missing. Viscosity
does not relax Jacobi, equivariance, surjectivity, or L² faithfulness, and it does not
populate the class.

Viscosity does real work outside the class. Leray's global weak solutions are Galerkin
limits, using the energy inequality for a projected equation whose bilinear term is not a
Lie bracket. That use of viscosity is untouched. The vanishing-viscosity limit and the
dissipative anomaly are untouched: the no-go has no viscosity parameter.

### 2.3. Named inputs the barrier inherits

The barrier has exactly the epistemic status of the no-go. It adds no input and removes
none.

| Input | Where it enters | Status |
| --- | --- | --- |
| `MultiplicityOne` | Record. Forces the content of every `g_N` and of `g_N / rad`. | Text (I1). Not Lean. |
| `KillingPairing` | Record. Nonzero Killing bracket, and a high-type bracket with a nonzero Killing component. | `κ(8,1,7) = -1/8` is Lean. The integral identity is text §5. |
| `LeviExcludes`, via `LeviInput` | Classification of the Levi quotient. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §11.4 with §14 and §18, as named in the `LeviInput` docstring. | Named input. `toLeviExcludes` is Lean; the classification is not. |
| `A4Classification` | Ternary only. Derived algebra is a sup-independent sum of `G`-stable 4-dimensional submodules. Stands for Papadopoulos (arXiv:0804.2662) and Gauntlett–Gutowski (arXiv:0804.3078). | Named input of `ternary_no_euclidean_closure`. The connectedness argument that SO(4) cannot permute the copies is only partly in Lean (`A4Classification` puts `G`-stability inside the input). |

Drop any one of the binary inputs and `s3_no_closure_general'` does not fire. In
particular the barrier says nothing about norms that are not SO(4)-invariant and not
uniformly bounded (`S3_NONCOMPACT_PROOF.md` §0.1, §11.1). That case is open, not excluded.

### 2.4. Who is in the class

The class is not a rigged box. On S² the same list of hypotheses is inhabited by
Hoppe–Zeitlin `su(N)` (`MATRIX_S3.md` §1; the S² rigidity prose in the header of
`ClosureRigidity.lean`). Zeitlin's truncation is a real construction: finite-dimensional
Lie–Poisson ODEs, used as a structure-preserving integrator for 2D Euler on the sphere.
Its existence is why emptiness on S³ is a theorem about that programme and not a
definition chosen so that the conclusion is automatic.

**Inside the empty class on S³.** A construction is inside when it supplies every field
of `GeneralClosure` and then passes to the limit. Under the named inputs, no such
construction exists. The constructions this actually forbids are the ones that would have
supplied those fields:

- An SO(4)-equivariant Hoppe–Zeitlin model of `SVect(S³)`: matrix algebras, or any other
  finite Lie algebras, with invariant norms, equivariant surjections, bracket consistency,
  and L² faithfulness. This is the matrix-model question `MATRIX_S3.md` asks, and the
  no-go answers it. It is a discretisation theorem.
- A proof of global regularity whose intermediate step is that model: geodesic flow on
  finite-dimensional Lie groups with SO(4) acting by isometries, limit identified with
  Euler on S³. No such proof is in the sources this repository cites
  (`MATRIX_S3.md` §2–§3, `S3_NONCOMPACT_PROOF.md` references). Those sources were checked
  as placement for the no-go, not as a survey of the regularity literature. See the
  residual risk in §5.
- The Euclidean ternary twin: a `TernaryClosure` of `C^∞(S³)` or of mean-zero functions,
  refuted by `ternary_no_euclidean_closure` once each bracket carries an
  `A4Classification`. This forbids an SO(4)-equivariant Euclidean 3-algebra quantisation
  of the Nambu bracket (the door `MATRIX_S3.md` §4 shuts). It is again a discretisation
  theorem. Clebsch variables write Euler through a Nambu bracket on functions; a
  regularity proof along that route that built finite Euclidean 3-algebras and passed to
  the limit would be in this twin class. That is not a published strategy for the
  millennium problem. Lorentzian and generalised 3-algebras are outside
  `A4Classification` and stay open.

**Outside the class.** These are the methods used on the regularity problem, and the
nearby geometric constructions the no-go already declines to kill.

- **Galerkin truncation drops Lie closure.** Take an SO(4)-invariant spectral cutoff
  `V_N ⊂ SVect(S³)` (eigenspaces of the Hodge Laplacian, or a bound on `(2a+1)(2b+1)`),
  `p_N` the L²-orthogonal projection, `B_N(u, v) = p_N[u, v]` for `u, v ∈ V_N`. For fixed
  smooth `f, g`, `p_N` is equivariant and eventually isometric in the sense
  `‖p_N f‖ → ‖f‖`, and `‖p_N[f, g] − B_N(p_N f, p_N g)‖ → 0`. `B_N` is skew. Jacobi fails:
  the Jacobiator of `B_N` sees the unresolved component `(1 − p_N)[·, ·]`. `GeneralClosure`
  demands `lie : IsLieBracket`, whose `jacobi` field is exactly this identity. A Galerkin
  family can fill every other field of the structure and still not be a `GeneralClosure`.
  Leray's proof, spectral proofs of short-time existence, and numerical pseudo-spectral
  Navier–Stokes are of this kind. They exist. A barrier that excluded them would be false.
  `galerkin_escapes_closure_floor` is not this fact. It says that dealiased 2D
  Fourier–Galerkin advection has separated rank at most five times its output cut
  (`BracketClassification.euler2D_no_excess`). The header of `ClosureRigidity.lean` uses
  it as the marker that dropping Lie closure escapes the matrix-multiplication cost. It
  does not mention `GeneralClosure`.
- **The ternary abelian tail** is the same phenomenon for 3-brackets. Text
  `TERNARY_S3.md` §0.3 and Lean `inputs_satisfiable_without_closure`: equivariant,
  surjective, Euclidean, L²-faithful, classified, and inconsistent on high modes. The
  hypothesis that fails is consistency, not existence of finite metric 3-algebras.
  `abelianIdentityFamily_not_consistent` is a 5-dimensional witness of that split, not an
  S³ theorem.
- **Energy methods, continuation criteria, mild solutions, partial regularity.**
  Beale–Kato–Majda, Prodi–Serrin, Ladyzhenskaya–Prodi–Serrin, Constantin–Fefferman–Majda,
  Escauriaza–Seregin–Šverák, Kato's mild iteration, Koch–Tataru, Caffarelli–Kohn–Nirenberg.
  Each one estimates the continuum solution, or a Galerkin approximation of it. None
  builds a finite-dimensional Lie algebra. Short-time existence in the
  Ebin–Marsden picture uses the infinite-dimensional group, smoothed, not a finite Lie
  quotient.
- **Axisymmetric Euler–Zeitlin (Modin–Preston, arXiv:2408.11204).** A genuine Lie–Poisson
  truncation on S³. It is equivariant under the stabiliser of an axis, not under SO(4).
  `S3_NONCOMPACT_PROOF.md` §9: no full SO(4) action with equivariant surjection exists on
  that algebra for `N ≥ 16`. Smaller symmetry puts it outside. Axisymmetric Euler without
  swirl is classically regular (Ukhovskii–Yudovich, Ladyzhenskaya) by a continuum
  argument, not by this truncation.
- **Non-associative fuzzy odd spheres** (Guralnik–Ramgoolam). The product is not
  associative, so the commutator need not satisfy Jacobi. Outside `IsLieBracket`, as
  `MATRIX_S3.md` §2 says.
- **Norms uncoupled from SO(4).** Open. Not a method anyone uses for regularity.
- **`T³`, `ℝ³`, and any proof that never mentions a finite Lie algebra.**

The straw-man test, stated flatly. The empty class has a real inhabitant on a different
manifold, so the definition matches a real discretisation programme. That programme is
not the regularity programme. On S², where the class is nonempty, global regularity of
Euler was proved from vorticity transport (Wolibner, Hölder, Yudovich), not by passing
to the limit in `su(N)`. On S³ the class is empty and regularity is open. Those two
facts do not imply each other. A transfer principle of the shape "every estimate that
proves regularity produces a `GeneralClosure`" would make the barrier non-vacuous, and
no such principle exists. Beale–Kato–Majda mentions `‖ω‖_∞` and no finite Lie algebra.
Inventing the transfer is the step this plan forbids. Weakening Jacobi until Galerkin
falls in is the other forbidden step: it saves a slogan by exiting the hypothesis of
the theorem.

The non-vacuous sentence, which is the no-go itself and needs no new name: there is no
SO(4)-equivariant Lie–Poisson discretisation of Euler on S³ with a symmetry-coupled norm
and L²-faithful bracket consistency. Geometric integrators in that class do not exist.
Papers that construct them on S², or axisymmetrically on S³, are consistent with the
theorem. A future paper that claims a full SO(4) Zeitlin model on S³, or a regularity
proof that cites one, is wrong if the named inputs stand. That is a filter on a class
of manuscripts, not a constraint on analysis.

---

## 3. Tao 2016, and barriers that actually fire

Tao, *Finite time blowup for an averaged three-dimensional Navier–Stokes equation*,
J. Amer. Math. Soc. **29** (2016), 601–674, arXiv:1402.0290, builds a nonempty class of
equations. The bilinear term is modified by a Fourier multiplier. The energy identity
`⟨B(u,u), u⟩ = 0` survives, and so does the work viscosity does in the energy balance.
One equation in the class has smooth finite-time blowup. Any proof of regularity for
true Navier–Stokes that used only estimates valid for every equation in the class would
prove regularity for the averaged equation. So those estimates are not enough. The class
of *equations* is nonempty. The class of *proofs* that cannot tell the equations apart
is what is blocked. Energy methods sit in the blocked class. That is why the barrier is
not a slogan.

The S³ closure statement has the opposite shape.

| | Tao 2016 | This no-go, packaged |
| --- | --- | --- |
| Object quantified over | A class of PDEs sharing the energy identity | A class of finite Lie approximation schemes |
| Is the class empty? | No. The averaged equation is exhibited and blows up | Yes, under the named inputs. `s3_no_closure_general'` |
| What is blocked | Proofs whose estimates apply verbatim to every equation in the class | Proofs that must exhibit an inhabitant of `GeneralClosure` |
| Does the blocked class contain the proofs people write? | Yes. Energy methods | No. See §2.4 |
| Blowup transferred to a cousin of the PDE | Yes | No cousin exists |

Calling the emptiness a "barrier in the spirit of Tao" is fair only as a warning about
packaging: both results say that a certain restricted method cannot succeed. The
mechanism does not copy. Tao keeps a shared estimate and changes the equation. The no-go
deletes the approximation and leaves the equation alone. There is no averaged Euler
equation in this argument, and no claim that energy methods fail. Tao's introduction is
where the energy-method moral is earned; it is not a corollary of `LeviExcludes`.

**Natural proofs.** Razborov–Rudich, *Natural proofs*, J. Comput. System Sci. **55**
(1997), block a class of circuit lower bounds that are constructive and large. The class
is occupied by the lower-bound techniques then in use, and a natural proof would also
break pseudorandom generators. The analogy would bite here if the regularity techniques
in use factored through `GeneralClosure`. Section 2.4 says they do not. A natural-proofs
barrier whose "natural" class is empty of known techniques is a vacuous barrier. That is
the diagnosis.

Barriers in the PDE literature that do constrain proofs people write, and that this
packaging must not be confused with:

- **Scaling.** For 3D Navier–Stokes the energy space is supercritical relative to the
  critical space `Ḣ^{1/2}`. A proof that uses only scale-invariant consequences of the
  energy inequality cannot close. This is the reason Tao's averaged equation is
  informative. The closure no-go does not see scaling.
- **Onsager and convex integration.** Below Hölder `1/3`, weak Euler solutions need not
  conserve energy (Isett; the admissible construction of Buckmaster–De Lellis–
  Székelyhidi–Vicol). Convex integration produces wild weak solutions of Euler. A proof
  of uniqueness or of energy conservation has to use regularity above that threshold.
  The blocked class is "arguments that apply to merely weak or low-Hölder solutions",
  and that class was a real target. Nothing here is a convex-integration statement.
- **The 2D enstrophy identity, which really does fail in 3D.** `WHY_THREE.md` records an
  explicit six-mode Galerkin field whose inviscid enstrophy production at `t = 0` is
  `+2`. The 2D regularity proof uses enstrophy control. That identity is false for 3D
  Galerkin Euler, on a field that lives in the Galerkin class of §2.4. This is the
  barrier in this repository that separates a method that works in 2D from the 3D
  equation. It does not use Lie closure. The S³ closure no-go is independent of it:
  one can have the enstrophy obstruction with no opinion about `su(N)`, and one can
  have the closure no-go with no opinion about enstrophy.

No PDE barrier of natural-proofs type was found in the documents read for this plan
beyond Tao's averaged equation, the Onsager threshold, supercriticality, and the
enstrophy identity just cited. This is not a claim that the PDE literature contains no
further example.

---

## 4. Lean stages

Recommended stage: one new file, no edits to the no-go files, no PDE, no attempt to
discharge `MultiplicityOne` or `KillingPairing`. The file is a named wrapper so a later
change cannot silently upgrade the no-go into a regularity theorem. If the wrapper is
not wanted, the mathematical content of this plan is already in
`s3_no_closure_general'` and the right action is to stop.

### Stage A — binary wrapper

File: `lean/mathlib/Unification/S3Barrier.lean`.
Planned namespace: `S3Barrier`, under `Unification` (not yet written).
About 140–180 lines, of which about 50 are the module docstring.

Docstring, mandatory, in the file rather than only here:

- The scheme type is empty because `GeneralClosure` plus `LeviExcludes` is empty.
- Dynamics are a field the proof does not read.
- Galerkin fails `IsLieBracket.jacobi` and is not covered.
- The result is S³ Euler kinematics. It is not a Navier–Stokes theorem, not a `T³`
  theorem, and not an energy-method theorem.
- Named inputs stay named inputs.

Structure `ClosureFactoringScheme M g`:

- `F : GeneralClosure M.toRecordModel g`
- `excludes : LeviExcludes M F`
- `dynamics : Prop`, with a docstring that any ODE-and-limit claim is stored here and
  is not inspected

Theorem `no_closure_factoring_scheme`:

```text
MultiplicityOne → KillingPairing → ClosureFactoringScheme → False
```

Proof: `s3_no_closure_general' M hM hK F excludes`. One line. Do not rewrite
`eventually_kN_le`.

`#print axioms` on the new theorem. Expected axioms: those of
`s3_no_closure_general'` and no others.

Declarations reused, and no others:

- `Unification.S3Closure.S3RecordModel` (defined in `S3Closure/Skeleton.lean`)
- `Unification.S3ClosureGeneral.GeneralClosure`
- `Unification.S3ClosureGeneral.MultiplicityOne`
- `Unification.S3ClosureGeneral.KillingPairing`
- `Unification.S3ClosureGeneral.LeviExcludes`
- `Unification.S3ClosureGeneral.s3_no_closure_general'`

`LeviInput.toLeviExcludes` stays at the call site that has a classification witness. The
wrapper takes `LeviExcludes` so it matches the narrowed theorem. Do not re-prove
`finrank_levi_le_248`.

### Stage B — compact wrapper, only if Stage A exists

Same file, about 30 lines. Structure `CompactFactoringScheme` holding a `CompactClosure`
and an `ExcludesType` at `(16, 14)`. Theorem by `s3_no_compact_closure'`.

Reuses `CompactClosure`, `ExcludesType`, `s3_no_compact_closure'` from
`Unification.S3Closure` (`Skeleton.lean`). Does not build a coercion into
`GeneralClosure`. `KillingCartanInput.toExcludesType` stays with the caller who has the
classification.

### Stage C — ternary wrapper, same file

About 40 lines. Structure `TernaryFactoringScheme` holding a `TernaryClosure` and
`∀ N, A4Classification (br N) (act N)`, plus an unread `dynamics : Prop`. Theorem by
`ternary_no_euclidean_closure`.

Reuses `TernaryRecordModel`, `TernaryClosure`, `A4Classification`,
`ternary_no_euclidean_closure`. The docstring points at `abelianIdentityFamily` and
`inputs_satisfiable_without_closure`: those show the inputs of the ternary theorem
without consistency, and they are not S³.

### Explicitly not stages

- A coercion `CompactClosure → GeneralClosure`. Needs an isometry from ad-invariance.
  Not required to say the class is empty. A separate piece of work, on the order of one or two
  hundred lines if it is done at all, and it is not part of the barrier.
- An instance of `S3RecordModel` on a concrete `SVect(S³)`. The header of
  `ClosureRigidity.lean` already records that mathlib does not have the `SU(2)`
  representation theory for the sphere lemma. This is the text-only half of both
  no-gos. Thousands of lines, and a different project.
- A Lean proof of `MultiplicityOne` or of `KillingPairing.cross`. Same project.
- The uniform-bound weakening of hypothesis 0. Text §0.1. Not formalised. Wrapping it
  means a new structure, not a new barrier.
- Any formalisation of the Euler equation, of `H^s`, or of a continuation criterion.
  The emptiness proof does not read `dynamics`. Building the PDE to leave it unread is
  scope creep, and a faithful formalisation is an architectural project this plan
  stops in front of.
- A theorem that energy methods, mild solutions, or Galerkin schemes produce a
  `GeneralClosure`. That theorem is false for Galerkin, and it is the transfer
  principle §2.4 forbids.
- An edit to `S3ClosureGeneral.lean`, `TernaryS3.lean`, `ClosureRigidity.lean`, or
  `Skeleton.lean`. The wrapper imports them.
- `galerkin_escapes_closure_floor` as a hypothesis or a lemma of the wrapper. Wrong
  statement for this purpose (rank of 2D advection, not Jacobi on S³).

Line count of the sources a wrapper should stay small beside: `S3ClosureGeneral.lean`
891 lines, `S3Closure/Skeleton.lean` 625, `TernaryS3.lean` 958. The barrier file should
stay under 200 lines. A file that restates the radical argument has left the plan.

---

## 5. Residual risks

- The regularity literature was not searched as a survey. The placement check in
  `MATRIX_S3.md` §6 is bounded. A paper that proves regularity of S³ Euler by exhibiting
  an SO(4)-equivariant finite Lie closure would be in the class and would be refuted by
  the no-go if the named inputs stand. No such paper is cited here. The vacuity claim
  is about the standard toolkit in §2.4, not about every sentence in every journal.
- `MultiplicityOne`, the analytic half of `KillingPairing`, and Killing–Cartan are
  inherited. An error in any one of them removes the barrier and the no-go together.
- The Lean theorem is conditional on those inputs. The text theorem is conditional on
  the same inputs plus the integral computation in `S3_NONCOMPACT_PROOF.md` §5. Neither
  is refereed.
- Hypothesis 0 can be weakened to a uniform operator bound in the text and cannot in
  the current Lean. Quoting the Lean wrapper as the full text theorem overclaims.
- Uncoupled norms remain open. They are not a back door for Zeitlin, which uses an
  invariant (in fact ad-invariant) metric. They are a back door for a pathological
  family nobody has constructed.
- `CompactClosure` and `GeneralClosure` are separate types. A compact-type regularity
  scheme is killed by `s3_no_compact_closure'`, not by forgetting to set
  `act_isometry`.
