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
  hypotheses — they walk through the ternary door, which this theorem leaves open (§4 conjectures
  it shut).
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

## 4. The headline conjecture: the ternary door closes too

**Conjecture.** There is no sequence of finite-dimensional metric 3-Lie algebras `t_N` with
SO(4)-invariant norms and linear maps `p_N : SVect(S³) → t_N` (or from C^∞(S³), feeding the Nambu
bracket) that is SO(4)-equivariant, surjective from the SO(4)-finite elements, asymptotically
consistent on the ternary bracket, and L²-faithful.

The proof route is the same two-step collision that killed the binary case:

1. **SO(4)-content.** Equivariance plus surjectivity plus multiplicity one upstairs forces every
   SO(4)-type of `t_N` into the record content, each at most once — this step is representation
   theory only and does not care whether the bracket is binary or ternary.
2. **Classification bound.** For positive-definite invariant metrics, Papadopoulos and
   Gauntlett–Gutowski cap the structure: sums of `A₄` and abelian. `A₄` is 4-dimensional, so the
   "semisimple" capacity is uniformly bounded — far below the binary 248. But the abelian summand
   is unbounded, so a large type kept alive by consistency and faithfulness has somewhere to sit;
   on an abelian summand the ternary bracket vanishes, and closing the route needs an argument
   that the surviving content cannot live where the bracket is zero — a nonvanishing argument
   this note does not supply.

Where it might fail, stated plainly: (i) the classification is for totally antisymmetric
3-brackets with positive-definite **ad-invariant** metrics — for merely SO(4)-invariant norms
there is no Levi–Malcev theory for Filippov algebras to run the radical-quotient argument
through, and that gap is real, not clerical; (ii) generalised 3-algebras (brackets not totally
antisymmetric, or Lorentzian metrics) escape the classification entirely, and
Ashwinkumar–Schmidt–Tan's anti-symmetrised products live closer to that world; (iii) ternary
word-consistency has to be formulated so that it neither trivialises (too weak to force content
into the metric part) nor smuggles in the binary theorem. Settling the positive-definite
ad-invariant case is the version worth proving first.

If the conjecture holds, the combined statement is clean: **on S³, with full SO(4) and a
symmetry-coupled norm, neither binary nor ternary finite brackets can carry the record.** What
survives of the matrix-model programme for S³ is then exactly the symmetry-broken
and non-associative constructions — which is, in fact, where the working models already live.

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

Text proofs, each two-model reviewed (compact-type: checked step by step against the Lean
formalisation, Killing–Cartan list as one named input; noncompact: hostile review, verdict
CORRECT-WITH-FIXES, all fixes applied). Not refereed. The placement in §1–§3 rests on arXiv-
verified ids for every paper cited, but the literature check is bounded, not exhaustive; the
novelty claim should be read with that weight and no more.
Hostile review (Grok, 4 Dec): OK-WITH-FIXES, applied.
