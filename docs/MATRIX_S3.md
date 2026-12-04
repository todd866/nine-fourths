# What the S³ No-Go Means for Matrix Models of the 3-Sphere

Status: companion note to `S3_NOGO_PROOF.md` and `S3_NONCOMPACT_PROOF.md` (this directory).
Both are text proofs, each reviewed by two models, neither refereed. The compact-type case is
also proved in Lean: `Unification.S3Closure.s3_no_compact_closure`, with two named inputs, the
shape of the S³ record (`S3RecordModel`) and the Killing–Cartan list (`KillingCartanInput`). See
`BRIDGES.md`. The non-compact case is being formalised. The literature placement below was checked against arXiv for every id cited,
but the check is not exhaustive — the claim "no prior theorem of this form" is a judgement from
a bounded search, not a survey.

**Words.** "2D" and "3D" name the **record domain** — the domain in which a flow is resolved and
registered — never the system. The field on S³ is the record of a high-dimensional whole, not the
whole; the question below is whether that record admits a faithful finite model, not whether some
phase space is finite.

## 1. The statement, in matrix-model language

The matrix-model question for S³ is the one Hoppe answered for S² (MIT thesis, 1982) and Zeitlin
turned into a truncation of 2D hydrodynamics (Physica D **49** (1991) 353): is there a sequence of
finite-dimensional Lie algebras — matrix algebras with the commutator bracket, or any other
finite Lie algebras — that converges — SO(4)-equivariantly, in L², with an SO(4)-invariant or
uniformly bounded norm — to the bracket algebra of divergence-free vector fields on the sphere?
On S² (with SO(3) in place of SO(4)), yes: `su(N)` with the rescaled commutator, equivariantly
under SO(3), faithfully in L². On S³, the answer is now a theorem, and it is no.

**Theorem (S³ closure no-go).** There is no sequence of finite-dimensional real Lie algebras
`g_N` — in particular, no matrix algebras with commutator brackets — together with linear maps
`p_N : SVect(S³) → g_N` such that all of the following hold:

- **SO(4)-equivariant:** SO(4) acts on each `g_N` by Lie-algebra automorphisms and
  `p_N(k·f) = k·p_N(f)`; `p_N` is onto from the SO(4)-finite fields.
- **Asymptotically bracket-consistent:** `‖p_N[f,g] − [p_N f, p_N g]‖ → 0` for every fixed pair
  `f, g` (only the single commutator word is needed).
- **L²-faithful:** `‖p_N f‖ → ‖f‖_{L²}` for every fixed `f`.
- **Normed compatibly with the symmetry:** either each `g_N` carries a positive-definite
  ad-invariant inner product (compact type, `S3_NOGO_PROOF.md`), or — strictly weaker — merely an
  SO(4)-invariant inner product or, weaker, a uniformly bounded SO(4)-action
  (`S3_NONCOMPACT_PROOF.md`). No compactness, no ad-invariance, no bound on the radical, no
  growth assumption.

The mechanism, in one breath: Peter–Weyl on S³ = SU(2) gives the divergence-free fields the
SO(4)-content `{V_{a,b} : |a − b| = 1}`, each type exactly once; multiplicity one forces the same
content on every `g_N`; casework through the Killing–Cartan list caps `dim(g_N/rad)` at 248; the
255-dimensional type `(a,b) = (8,7)` therefore lands in the radical for every `N`; and bracket-
consistency and L²-faithfulness then keep a Killing `su(2)` alive there, contradicting the
radical's solvability.

**The S² contrast is what makes this bite.** The identical hypotheses on S² are satisfied by
Hoppe–Zeitlin `su(N)`: the SO(3)-content of the 2D record is one copy of each integer spin, and
`su(N)` reproduces exactly that, for every `N`. The no-go is therefore not a remark about
infinite-dimensional phase spaces or a failure of some quantisation method — it is a property of
the record domain's symmetry content. The standard structural excuse (Berezin–Toeplitz
quantisation needs a Kähler structure, which odd spheres lack — Bordemann–Meinrenken–
Schlichenmaier, hep-th/9309134) only says one machine has no input; the theorem says no machine
of this shape exists.

What is proved is a no-go for SO(4)-equivariant finite closures with invariant norms. We have not found a published theorem of this form (bounded check, §6); Zeitlin-style remarks that "3D has no analogue" are common. Its placement against the closest prior statements is in §3; we make no priority claim beyond that.

## 2. Exactly what it does not exclude

The theorem is about binary brackets, full SO(4), and symmetry-coupled norms. Each wall of that
box has a live construction on the other side.

- **Ternary and Nambu regularisations.** The bracket that S³ wears naturally in the membrane
  literature is the Nambu 3-bracket, and the no-go says nothing about 3-brackets.
  Trzetrzelewski (arXiv:1206.7060) claims a quantisation of S³ via a 3-algebra;
  Ashwinkumar–Schmidt–Tan (arXiv:2103.06666) regularise Tⁿ using anti-symmetrised matrix
  products. Neither is a sequence of Lie algebras with commutator brackets, so neither meets the
  hypotheses — they walk through the ternary door, which this binary theorem leaves open (§4: shut
  for Euclidean 3-algebras, open for Lorentzian and generalised ones).
- **Non-associative fuzzy odd spheres.** Guralnik–Ramgoolam (hep-th/0101001) and Ramgoolam
  (hep-th/0105006) build fuzzy S³ and S⁵ as projected matrix algebras whose product is
  non-associative. A non-associative algebra's commutator need not satisfy Jacobi, so these are
  not Lie algebras and sit outside the class. Their multiplicity obstruction — matrix algebras
  cannot carry the harmonic content of C^∞(S³) with the right multiplicities — is the closest
  published relative of our content argument, but it concerns the function algebra, not
  SVect(S³) as a Lie algebra, and has no asymptotic-consistency formulation.
- **Regularisations that break SO(4).** Modin–Preston (arXiv:2408.11204) quantise axisymmetric
  3D Euler on S³ on `su(N) ⋉ u(N)_ab`. This is a genuine, working construction, and it is
  excluded from the class for a sharp reason: it is equivariant only under the subgroup fixing
  the chosen axis, and `S3_NONCOMPACT_PROOF.md` §9 shows no full SO(4)-action with equivariant
  surjection can exist on that algebra for `N ≥ 16` at all. What it escapes by is smaller
  symmetry, not non-compactness. Any model willing to break SO(4) is untouched.
- **Norms uncoupled from SO(4).** The noncompact theorem needs the inner products on `g_N`
  SO(4)-invariant (or the action uniformly bounded, or convergence uniform on orbits). For
  completely arbitrary norms the question is open (`S3_NONCOMPACT_PROOF.md` §0.1, §11.1); we
  believe that class is degenerate — the hypotheses lose contact with the symmetry they quantify
  over — but that is a judgement, not a proof.

A model builder reading only this section should conclude: the SO(4)-equivariant Lie-algebra road
to a fuzzy S³ with a symmetry-coupled norm is closed; the ternary, non-associative,
symmetry-broken, and norm-uncoupled roads are not — yet.

## 3. Adjacent no-gos, and how this one differs

Three families of prior obstruction live near this theorem. None subsumes it, and it subsumes
none of them.

- **Dito–Flato–Sternheimer–Takhtajan (hep-th/9602016):** no conventional deformation quantisation of the
  Nambu bracket; quantising it forces the nonstandard Zariski machinery. That is a
  deformation-theoretic no-go about the **3-bracket's formal quantisation**, with no finite-
  dimensional approximation statement and nothing about the Lie 2-bracket on SVect(S³). Ours is
  the complementary axis: finite-dimensional, asymptotic, binary.
- **Metric 3-Lie algebras are A₄:** Papadopoulos (arXiv:0804.2662) and Gauntlett–Gutowski
  (arXiv:0804.3078) proved that the only finite-dimensional 3-Lie algebra with a
  positive-definite invariant metric is `A₄` (plus abelian summands) — the no-go that pinned
  down the Bagger–Lambert (arXiv:0711.0955) and Gustavsson (arXiv:0709.1260) models to one
  interacting example. That is a genuinely finite-dimensional ternary rigidity theorem, but it
  classifies algebras; it says nothing about **approximation** — whether a sequence of such
  algebras can converge to a continuum bracket. It is an input to §4 below, not a competitor.
- **The Kähler wall:** Bordemann–Meinrenken–Schlichenmaier (hep-th/9309134) prove the S²
  convergence that Zeitlin uses, by Berezin–Toeplitz quantisation of compact Kähler manifolds.
  S³ is odd-dimensional, so the method does not even start — but a method failing is not a
  no-go. Our theorem converts that absence into an impossibility.
- **Fuzzy odd spheres:** Ramgoolam (hep-th/0105006) shows the natural projected matrix
  construction of fuzzy S³ is non-associative (the non-associativity vanishing only at large N);
  Guralnik–Ramgoolam (hep-th/0101001) construct an SO(4)-invariant non-commutative 3-sphere
  that becomes classical at large N. One construction failing, and one positive construction of
  a function algebra — neither quantifies over a class, and neither concerns the Lie algebra
  SVect(S³). Incomparable with ours, and not contradicted by it.
- **Rigidity of the torus algebra:** Hoppe (hep-th/9602020) records that the Lie algebra of
  volume-preserving diffeomorphisms of `T^M` cannot be deformed when `M > 2`. Formal deformation
  rigidity of the infinite-dimensional algebra neither implies nor is implied by a no-go for
  sequences of finite approximants; it is also on the torus, not S³ (we have not checked the
  body's exact statement).

Placement, in one sentence: to our knowledge, no prior work states or implies a no-go for
*binary* finite-dimensional Lie-algebra closures of divergence-free fields on S³ under
SO(4)-equivariance, surjectivity, bracket consistency and L²-faithfulness with SO(4)-invariant
(not ad-invariant) norms; the closest prior obstructions — the A₄ classification of metric
3-Lie algebras and the non-associativity of fuzzy S³ — live in the ternary or associative
category, and neither implies nor is implied by this statement. Not checked: Zeitlin's 1991
full text, the body of Hoppe hep-th/9602020, the "impossibilities" section of
Dito–Flato–Sternheimer–Takhtajan, the convergence mode of Trzetrzelewski's S³ byproduct, and
the secondary fuzzy-S³ literature.

What is new here, against all of these: the hypotheses are Lie (binary), asymptotic (consistency as
a limit, which also disposes of the cheap remark that the simple algebra SVect(S³) has no finite
quotients — the maps `p_N` are not homomorphisms), and the norms need only SO(4)-invariance,
weaker than the ad-invariant metrics in the 3-algebra classification. The S²/S³ contrast, with
Zeitlin surviving every hypothesis, shows the class is not vacuously rigged.

## 4. The ternary door: closed for Euclidean 3-algebras, open beyond

**Status.**
- Euclidean (positive-definite, ad-invariant) 3-algebras: closed. See `TERNARY_S3.md`, which has one named input, the A₄ classification (Papadopoulos, arXiv:0804.2662; Gauntlett–Gutowski, arXiv:0804.3078). Text proof, not refereed, no Lean.
- Lorentzian and generalised/ABJM 3-algebras: open.

**What is proved.** There is no sequence of finite-dimensional real 3-Lie (Filippov) algebras
`t_N`, each with a positive-definite ad-invariant metric, together with linear maps
`p_N : C^∞(S³) → t_N` feeding the Nambu bracket, that is all of:
- SO(4)-equivariant, with SO(4) acting by automorphisms;
- surjective from the SO(4)-finite elements;
- asymptotically consistent on the ternary bracket;
- L²-faithful.

**The route.** The algebra `t_N` splits orthogonally into a centre plus copies of `A₄`. SO(4) is
connected, so it cannot permute the copies and must fix each one. Each copy is therefore a
4-dimensional SO(4)-module. Schur's lemma then rules out embedding a larger record type (the
9-dimensional `H₂`) in the `A₄` part, so that type lands in the centre, where every bracket
vanishes. Explicit Nambu triples on S³ are nonzero (`{x₁,x₂,x₃} = −x₄`; a pure `H₃` triple has
an `H₁` component of `−π²/240`). So consistency and faithfulness are contradicted. The numbers are
rechecked in sympy: `check/s3_ternary_numbers.py`.

**Open cases:**
1. Merely SO(4)-invariant norms that are not ad-invariant. Filippov algebras have no Levi–Malcev
   theory to run a radical-quotient argument through. `TERNARY_S3.md` records how far its
   computations carry this case.
2. Lorentzian metrics, and generalised 3-algebras whose brackets are not totally antisymmetric.
   These escape the classification. This is where the M2-brane programme moved once the Euclidean
   case proved too small, and Ashwinkumar–Schmidt–Tan's anti-symmetrised products sit near it.

**The combined statement.** On S³, with full SO(4) and a symmetry-coupled norm, neither binary Lie
brackets nor Euclidean ternary brackets can carry the record. The finite constructions that survive
break the symmetry, are non-associative, or use indefinite 3-algebra metrics. That is where the
working models already live.

## 5. Extensions, briefly (open)

- **S^{2n+1}.** The multiplicity-one input has the right shape: coclosed 1-form harmonics on Sⁿ
  are multiplicity-one per degree (Ikeda–Taniguchi 1978, already the cross-check in the S³
  proof). But the 248 casework is `sl₂ ⊕ sl₂`-specific and would need redoing for
  so(2n+2)-content with no a-priori uniform bound, and the noncompact proof's §5 mechanism (the
  κ vector-operator computation) leans on the group trivialisation S³ = SU(2); S⁵ is not a Lie
  group, so that step does not transfer as written. Plausible, open.
- **Full Vect(S³).** The record content gains the gradient types `V_{j,j}`; multiplicity one
  survives. But no invariant inner product on Vect is natural — L² is not even
  bracket-compatible there — so the faithfulness hypothesis loses its meaning and the statement
  would need rebuilding around a different pairing. Likely extendable in form, less motivated,
  open.

## 6. Status

Binary case: both halves are proved in Lean, each with named inputs. The compact case is
`Unification.S3Closure.s3_no_compact_closure'`. The non-compact case is
`Unification.S3ClosureGeneral.s3_no_closure_general'` (independent hollowness review: sound). Text
proofs: the compact case is checked step by step against the Lean; the non-compact case had a
hostile review (verdict CORRECT-WITH-FIXES, all fixes applied).
Euclidean ternary case: a text proof only (`TERNARY_S3.md`), with its numbers rechecked in sympy.
None of this is refereed. The placement in §1–§3 rests on arXiv-
verified ids for every paper cited, but the literature check is bounded, not exhaustive; the
novelty claim should be read with that weight and no more.
Hostile review (4 Dec): OK-WITH-FIXES, applied.
