# Pulse dynamics and the geometry of actual path products

**Branch:** [proof/pulse-dynamics-geometry](https://github.com/todd866/nine-fourths/tree/proof/pulse-dynamics-geometry). The proof modules and their imports into the default pulse and audit roots are included on this branch. No download or file-copy step is needed; see [INTEGRATION.md](INTEGRATION.md) for the proof-spine placement and verification commands.

## Result

The pulse module supports three precise extensions:

1. An equivalence of the entire lift/evolve/collapse diagram preserves every later record and the ambient dynamics. The existing `SameShape` relation preserves only the collision partition of one record.
2. Actual path products form the nonlinear set of tensors whose shared-index slices have matrix rank at most one. Their compressed records are exactly the matrices of rank at most the shared width.
3. Under slice-dependent scalar evolution, the compressed record supports autonomous dynamics exactly when all slice weights agree. With distinct known weights, a finite history determines the tensor; if the initial matrix record has full inner rank, **two records suffice**.

These are algebraic results about the pulse interface. No H1 hypothesis, turbulence identification, or complexity exponent is used. The continuous manifold and dimension results below are separately identified as mathematical proofs on paper. Full proofs of those results and boundary examples are in [GEOMETRY.md](GEOMETRY.md).

## Repository and coordination

The initial inspection used main commit `5117b79779a07f53eb8e25bc4b8d4399ddf6a1ef` on 5 December 2026. GitHub returned no open work claims and no open pull requests; only `main` was listed. The local workboard found no overlaps. A separate worktree and branch, `proof/pulse-dynamics-geometry`, were created before editing.

A subsequent fetch found `15a6d9bbd9fe2f3b1041aa736a12845390ac5eff`, which adds `OscillatorArrow.lean` and shared import/audit entries. Those changes do not overlap this contribution. The worktree was fast-forwarded to that commit before the standalone extension validation.

Before branch handoff, the contribution was rebased onto main commit `f46bcd2865139cd45c44833792f4bc97e93a2dfc`, retaining the concurrent `PageWootters` and `MetatimeArrow` additions. The aggregate import root `Unification.PulseExtensions` is now imported by both shared roots, `Pulse.lean` and `Audit.lean`. Existing-source changes comprise those two imports and a wording-only correction in a `MetatimeArrow` doc comment, which prevents the existing source scanner from mistaking prose for a prohibited proof command. `PulseCycle.lean`, `DimensionalPulse.lean` and the H1 modules are untouched. A separate verifier checks the extension and its local axiom audits. No remote work claim, PR, or message was published. Remote claims and local worktrees cannot reveal unposted work on other machines.

## 1. The exact boundary of SameShape

For a pulse with lift L, evolution F and collapse C, the current record is

    record(x) = C(F(L(x))).

Its code relates two inputs precisely when these records agree. `SameShape p q` says that a bijection of input carriers preserves and reflects this relation. It does not mention an intertwining of F with the other evolution map. It cannot therefore imply agreement of periodic points, transient behavior, or future observations.

### Strict counterexample

Use a hidden Boolean state, identity lift, and constant Unit-valued collapse. One pulse evolves by the identity; the other flips the Boolean. Both have the same collision relation and the same entire record history. Every state of the first is fixed, while neither state of the second is fixed. No bijection conjugates these evolutions.

The file `PulseDynamics.lean` proves this with `hidden_sameShape`, `hidden_all_records_eq`, and `hidden_not_dynamicalEquiv`. The example uses identical carriers and a surjective collapse, so the failure is not due to extra unused records or different cardinalities.

### Full diagram equivalence

The new `Pulse.DynamicalEquiv p q` supplies equivalences eX, eY, eR satisfying

    eY ∘ Lp = Lq ∘ eX,
    eY ∘ Fp = Fq ∘ eY,
    eR ∘ Cp = Cq ∘ eY.

Induction gives eY(Fp^t(y)) = Fq^t(eY(y)). Substitution into the collapse equation proves transport of C(F^t(L(x))) for every t. At t=1 this gives the original record map and implies `SameShape`. Injectivity of eY gives equality of all periodicity predicates Fp^t(y)=y, including the fixed-point predicate.

`reindexDynamicalEquiv` exhibits the existing `Pulse.reindex` construction as a full diagram equivalence. Thus reindexing already has a stronger invariant than the original collision-shape theorem records; arbitrary pairs satisfying `SameShape` do not inherit that invariant.

The construction uses equivalences of sets. A topological conjugacy would additionally need homeomorphisms, and a smooth conjugacy would need suitable diffeomorphisms. Repeated ambient evolution on Y is also different from repeating a complete pulse with feedback: the current `Pulse X Y R` contains no R-to-X reset map. Any recurrent pulse model must provide that feedback explicitly.

## 2. When a collision code carries dynamics

Let f:S→S be an explicitly supplied step and c a setoid on S. A step on the quotient satisfying

    next([x]) = [f(x)]

exists if and only if c is forward invariant:

    c(x,y) implies c(f(x),f(y)).

Necessity follows by applying `next` to equal classes. Sufficiency is `Quotient.map`; the resulting step is unique. This is `exists_quotientStep_iff`, with `quotientStep_unique`.

For an observation h:S→R, define the complete forward history and its equivalence relation by

    history(x)(t) = h(f^t(x)),
    x ~∞ y iff h(f^t(x)) = h(f^t(y)) for every t ≥ 0.

This relation is forward invariant and contained in the instantaneous record relation. Moreover, every forward-invariant relation contained in the instantaneous relation is contained in ~∞. Equivalently, ~∞ is the coarsest refinement of the instantaneous partition that makes the step well-defined. The direction of refinement matters: adding future observations can split a current collision class.

The quotient S/~∞ is equivalent to the set of histories that actually occur, and this equivalence intertwines the quotient dynamics with the left shift of histories. `historyCodeEquivRange_step` proves this dynamical statement, beyond a bare equivalence of quotient carriers.

Full histories determine a hidden conjugacy only with an observability condition. `conjugates_of_history_eq` proves that if a bijection e matches complete histories and the target history map is injective, then e(f(x))=g(e(x)). The Boolean counterexample proves why the injectivity hypothesis cannot be omitted.

For finite-dimensional linear systems, the corresponding unobservable subspace is the intersection of ker(CF^t). Cayley–Hamilton reduces the intersection to t=0,...,d−1, where d is the state-space dimension. This familiar linear specialization is explained here; the new Lean module proves the general set-theoretic construction rather than this additional finite-dimensional specialization.

## 3. The correct carrier for actual path products

Let A be m-by-n and B be n-by-p over a field K. Write

    Φ(A,B)ijk = Aij Bjk,
    Tj = A[:,j] B[j,:],
    κ(T) = sum_j Tj.

Each Tj has rank at most one; zero slices must be included. Define

    S = {T : rank(Tj) ≤ 1 for every j}.

The module `PathProductGeometry.lean` proves all of the following equivalent:

- T is in the image of Φ;
- every Tj is an outer product;
- every Tj has rank at most one;
- every two-by-two minor in every Tj vanishes.

The converse is constructive apart from choosing pivots: for a nonzero slice M, choose M[i0,k0]≠0 and set u[i]=M[i,k0], v[k]=M[i0,k]/M[i0,k0]. The minor equation gives M=u v. The zero slice is immediate. No algebraic closure or infinite-field assumption is needed.

`RealizableTensor` is a subtype, not a submodule. A concrete two-by-two example proves that realizability is not closed under addition. Restricting contraction to this subtype gives

    image(κ|S) = {M : rank(M) ≤ n}.

Consequently the restricted contraction is surjective onto all matrices exactly when n≥min(m,p). The original ambient contraction is surjective for every n>0. For example, with inner width one, the ambient contraction can output the two-by-two identity, but no actual one-path product can.

The constrained collision quotient is equivalent to the subtype of rank-at-most-n matrices. This is the correct replacement for the unrestricted linear quotient when the state carrier consists of actual path products.

## 4. Gauges, dimensions and actual collisions

Three objects must be distinguished: a factor pair (A,B), its tensor Φ(A,B), and its matrix record AB.

Independent nonzero scalings of column j of A and the reciprocal scaling of row j of B leave Φ(A,B) unchanged. On the locus of nonzero slices, these scalings are exactly the ambiguity between factor pairs describing the same tensor. General G in GL_n acts by (A,B)↦(AG,G⁻¹B), preserving AB while usually changing the tensor.

For m,p>0, the rank-at-most-one cone has dimension m+p−1. Therefore S has dimension n(m+p−1), rather than the ambient mnp. These are algebraic dimensions, or dimensions of the nonzero smooth strata over R or C; they are not `Module.finrank` of the nonlinear subtype.

If rank(M)=n, every factorization AB=M has full inner rank. Fixing one factorization gives a unique G in GL_n for every other factorization. Removing the diagonal scalar redundancy gives the exact ordered-tensor fibre

    {T in S : κ(T)=M} ≅ GL_n(K)/D_n(K),
    dimension = n²−n.

Here D_n is the group of invertible diagonal matrices. This is a right-coset space, not generally a quotient group. These homogeneous-space and dimension statements are proved in GEOMETRY.md; they are not presented as compiled algebraic-geometry theorems.

Exceptional records can have different fibres. With m=p=n=2, the ambient contraction kernel has dimension 4, a full-rank actual fibre has dimension 2, and the zero-record actual fibre {(S,−S): rank S≤1} has dimension 3. Rank-one records can have reducible fibres. This rules out using the ambient nullity as a universal count of actual hidden degrees of freedom.

Information loss still occurs on the constrained carrier. The Lean theorem `realizedContract_not_injective` constructs two opposite nonzero rank-one slices whose sum is zero, for m,p>0 and n≥2. For n=1, contraction is injective on tensors, although factor pairs can still differ by scaling.

## 5. A bridge between geometry and dynamics

For known fixed weights w_j, evolve the actual slices by

    Ew(T)j = w_j Tj.

This preserves realizability and produces the next matrix record A diag(w) B. `readoutClosed_iff` proves that the instantaneous collision relation is forward invariant on S if and only if all weights are equal, assuming m,p>0.

If all weights equal c, the record step is simply M↦cM. Conversely, put a nonzero rank-one Q in slice j, −Q in slice k, and zeros elsewhere. Its current record agrees with the zero tensor, but its next record is (w_j−w_k)Q. Closure forces w_j=w_k. The proof works in every characteristic.

A full-rank example makes the hidden effect visible. For two-by-two factors G(t)=[[1,t],[0,1]] and G(t)⁻¹, the actual slices are

    T1(t) = [[1,−t],[0,0]],    T2(t) = [[0,t],[0,1]].

Every current record is I. The next is [[w1,t(w2−w1)],[0,w2]], so distinct weights expose t in one step. This is a collision between different admissible tensors, with different future records.

### Finite-history recovery

The record at time t is Ht(T)=sum_j w_j^t Tj. Distinct weights make the first n records injective on the entire ambient tensor space, by the Vandermonde determinant. `first_n_records_injective` proves this. It is a sufficient bound; it does not claim n records are necessary on S.

### Two-record theorem

Suppose the weights are distinct and the initial matrix record has rank n. Then

    M = sum_j Tj,
    N = sum_j w_j Tj

uniquely determine every ordered slice Tj. This is `two_records_determine_realizable`; `two_records_determine_pathProducts` is the factor version.

**Proof.** Let AB=CD and A diag(w) B=C diag(w) D. The rank condition gives a left inverse L of A and a right inverse R of D. Set G=BR. The first equality gives AG=C; cancellation using L gives B=GD. Applying L on the left and R on the right of the second equality gives diag(w)G=G diag(w). Entrywise, (w_i−w_j)Gij=0. Distinct weights force G to be diagonal. Hence

    Cij Djk = (Aij Gjj) Djk = Aij Bjk

for every i,j,k. The theorem is also proved under the explicit one-sided-inverse assumptions, without the rank hypothesis.

An intrinsic reconstruction is given in GEOMETRY.md: define E on im(M) by E(Mx)=Nx, then apply the labelled spectral projector for w_j to M. This also explains the repeated-weight case: equal-weight groups are recovered, while individual slices within each group can remain ambiguous.

The hypotheses have concrete limits. Equal weights can hide a full-rank shear family forever. For n=3, distinct weights alone do not make two records sufficient for rank-deficient records. Unknown ordering of weights leaves a simultaneous permutation ambiguity. Zero weights are allowed for the two-record theorem, but the full-rank stratum is preserved under further evolution only if all weights are nonzero. Exact recovery does not assert numerical stability for nearly coincident weights or nearly deficient factors.

## 6. Formal interface and validation

| File | Main declarations |
|---|---|
| `Unification/PulseDynamics.lean` | `Pulse.DynamicalEquiv`, `reindexDynamicalEquiv`, `DynamicalEquiv.sameShape`, `hidden_not_dynamicalEquiv`, `exists_quotientStep_iff`, `historyCode_greatest`, `historyCodeEquivRange_step`, `conjugates_of_history_eq` |
| `Unification/PathProductGeometry.lean` | `isRealizable_iff_slice_minors`, `isRealizable_iff_slice_rank`, `matrix_factorization_iff_rank_le`, `realizedContract_surjective_iff`, `realized_code_equiv_rank`, `pathProducts_eq_iff_scale_gauge`, `realizedContract_not_injective` |
| `Unification/PathProductDynamics.lean` | `weightedStep_isRealizable`, `readoutClosed_iff`, `first_n_records_injective`, `two_records_determine_pathProducts_of_inverses`, `two_records_determine_pathProducts`, `two_records_determine_realizable` |
| `Unification/PulseExtensions.lean` | Aggregate import root for the three modules, included by the default pulse and audit roots |

The existing project pins Lean 4.36.0 and Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository root, run:

```sh
bash writeups/pulse-dynamics-geometry/verify.sh
```

The verifier builds the aggregate root, rejects unfinished proof shortcuts or new axiom declarations in the contribution, and checks the local axiom audit output. See [VERIFICATION.md](VERIFICATION.md) for completed checks and the boundary between compiled results and mathematical extensions.

## References and positioning

The original interface and its existing guarantees are in [PulseCycle.lean](https://github.com/todd866/nine-fourths/blob/15a6d9bbd9fe2f3b1041aa736a12845390ac5eff/lean/pulse/Unification/PulseCycle.lean) and [DimensionalPulse.lean](https://github.com/todd866/nine-fourths/blob/15a6d9bbd9fe2f3b1041aa736a12845390ac5eff/lean/pulse/Unification/DimensionalPulse.lean).

The GL_n factorization fibre and differential geometry are standard; see Absil, Amodei and Meyer, [Two Newton methods on the manifold of fixed-rank matrices endowed with Riemannian quotient geometries](https://arxiv.org/abs/1209.0068), equation (6) and Section 2. The two-record theorem is a known-weight specialization of simultaneous-diagonalization or matrix-pencil recovery; see Janzamin, Ge, Kossaifi and Anandkumar, [Spectral Learning on Matrices and Tensors](https://arxiv.org/abs/2004.07984), Section 3.6 and Theorem 3.9. The implemented Vandermonde argument uses Mathlib's [Vandermonde development](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Vandermonde.html).

The contribution is the precise extension of the pulse interface and its formally checked links between admissible geometry, collision partitions, autonomous quotient dynamics, and recovery from future records. It does not establish a new physical law or a computational lower bound.
