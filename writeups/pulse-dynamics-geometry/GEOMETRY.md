# Detailed proofs: path-product geometry and observation

Mathematical derivations for the pulse extension, developed against main commit
`5117b79779a07f53eb8e25bc4b8d4399ddf6a1ef` and integrated against
`15a6d9bbd9fe2f3b1041aa736a12845390ac5eff`. The companion README maps the
results to Lean declarations and distinguishes compiled proofs from the
geometry proved here on paper. No hypothesis H1 is used.

Throughout, K is a field, m,p are positive, n is nonnegative,
A is m-by-n and B is n-by-p. Write

- Phi(A,B) = T with slices T_j = a_j b_j, where a_j is column j of A and
  b_j is row j of B;
- S = {T : rank T_j <= 1 for every j};
- kappa(T) = sum_j T_j, so kappa(Phi(A,B)) = AB;
- mu(A,B) = AB.

The rank bound is **at most one**. A slice is zero if either factor is zero.
The distinction between the factors (A,B), the tensor T, and its record AB
is essential throughout.

## 1. Exact admissibility and record image

Every actual slice satisfies all 2-by-2 minor equations

    T_ijk T_i'jk' = T_ijk' T_i'jk.

Conversely, if all these equations hold for one slice S and S is nonzero,
choose a nonzero pivot S_i0k0. Define u_i = S_ik0 and
v_k = S_i0k / S_i0k0. The minor equation with the pivot gives
S_ik = u_i v_k. A zero slice uses u=v=0. Apply this independently for each
j to prove S = image Phi, over any field, without algebraic closure.

The record image is exactly the matrices of rank at most n:

    image(kappa restricted to S) = {M : rank M <= n}.

Forward: rank(sum_j a_j b_j) <= sum_j rank(a_j b_j) <= n.
Reverse: choose a basis of im M, factor M through K^r with r=rank M,
and pad the factorization with n-r zero columns/rows.

Consequently kappa|S is onto all m-by-p matrices exactly when
n >= min(m,p). This differs from unrestricted contraction, which is onto
as soon as n>0. For n=1, actual outputs are precisely rank-at-most-one
matrices even though the ambient linear contraction is an isomorphism.

## 2. Parameter gauges and the dimension of S

If uv = u'v' is a nonzero rank-one outer product, then there is a unique
c in K^* with u'=cu and v'=c^-1 v. For example, choose k with v_k != 0;
equality of the k-th columns makes u' proportional to u; nonzero outer
products force the proportionality scalar nonzero; cancellation gives
its effect on v'. Thus, on the locus where every T_j is nonzero, the
fibre of Phi is exactly (K^*)^n acting by independent column/row scaling.

This diagonal gauge changes factor descriptions but not T itself.
General mixing G in GL_n can change T, while preserving its sum:

    (A,B) -> (AG, G^-1 B),  mu(AG,G^-1 B)=AB.

Over R, C, or as an algebraic variety over K, the rank-at-most-one cone
in m-by-p matrices has dimension m+p-1. Hence

    dim S = n(m+p-1).

A nonzero-pivot coordinate chart proves the first formula directly:
one pivot column contributes m parameters, one pivot row contributes p,
and the shared nonzero pivot is counted twice. This is a manifold
dimension on the nonzero locus and a variety dimension globally. It is
not `Module.finrank K S`: S is not usually a vector subspace.

At the zero slice, factorization fibres are exceptional:

    {(u,v) : uv=0} = ({0} x K^p) union (K^m x {0}).

The rank-one cone is singular at 0 if m,p>=2, but not when m=1 or p=1.
Dimensions are real over R, complex over C, and algebraic in the
general-field interpretation. Over finite fields, dimension refers to the
algebraic variety, not a count of its K-points.

## 3. Exact product-fibre classification at full inner rank

### Theorem

Suppose rank M=n, hence n<=min(m,p), and fix A0 B0=M. Then every
factorization AB=M is uniquely of the form

    A=A0 G,  B=G^-1 B0,  G in GL_n(K).

### Proof

Both A0 and A are injective maps K^n -> K^m, and both B0 and B are
surjective maps K^p -> K^n, because their product has rank n. Therefore
im A=im M=im A0. The map G=A0^-1 A, where A0^-1 denotes the inverse
of A0 onto its image, is an automorphism of K^n and is the unique map
satisfying A=A0 G. From A0 G B=A0 B0 and injectivity of A0, get G B=B0,
hence B=G^-1 B0. The reverse implication is multiplication associativity.

For a version with explicit matrices: choose L0 with L0 A0=I and R0
with B0 R0=I; G=L0 A. To show it is invertible one can also choose
L with LA=I, prove A0=A H for H=L A0, and cancel to get GH=HG=I.

### Corollary: actual ordered tensor fibres

Every slice in a rank-n decomposition of M is nonzero. Two matrices
G,H give the same ordered tensor precisely when H=G D for an invertible
diagonal D. Thus the exact fibre is

    {T in S : kappa(T)=M}  bijective to GL_n(K)/T_n(K),

where T_n is the diagonal torus and `/` means right cosets, not a
quotient group: T_n is generally not normal. Over R or C this is the
usual smooth homogeneous-space description; algebraically it is a
homogeneous variety. In particular

    dim {T : kappa(T)=M} = n^2-n.

This is exact for every rank-n record, not only generic ones.
For n=1 there is one actual tensor for each rank-one record. Factor
pairs are still nonunique under one nonzero scalar, but that ambiguity
was already removed by passing from factors to T.

### Finite-field count

For K=F_q the same classification is a finite-set bijection and the
diagonal action is free, giving

    # {T in S : kappa(T)=M}
      = |GL_n(F_q)| / (q-1)^n
      = (product_{k=0}^{n-1} (q^n-q^k)) / (q-1)^n.

For n=2 this is q(q+1). No factor of n! appears: the intermediate index
j labels the slices. If slices are deliberately considered unordered,
a further free permutation action gives a quotient by the monomial
group and divides this count by n!.

## 4. Local differential dimensions and exceptional fibres

The derivative of multiplication, over R or C, is

    Dmu_(A,B)(U,V) = UB + AV.

The identical expression is the algebraic first-order variation over
an arbitrary field. Let a=rank A and b=rank B. The first summand ranges
over matrices whose row space lies in row(B), a space of dimension mb.
The second ranges over matrices whose column space lies in im(A), a
space of dimension ap. Their intersection has dimension ab: after
choosing bases adapted to those two spaces, it is the a-by-b corner.
Thus

    rank Dmu = mb+ap-ab = mp-(m-a)(p-b),
    dim ker Dmu = n(m+p)-mb-ap+ab.

For every nonzero slice, the derivative of (u,v)->uv is
(du,dv)->du v+u dv. Its kernel consists exactly of (c u,-c v), hence
has dimension 1. With every slice nonzero, DPhi is onto the tangent
space of S and has n-dimensional kernel. Therefore

    dim ker D(kappa|S)_T
      = n(m+p-1)-mb-ap+ab.

At maximal generic ranks a=min(m,n), b=min(n,p), with
r=min(m,n,p), this becomes

    generic fibre dimension = n(m+p-1)-r(m+p-r).

For n<=min(m,p) and rank M=n, it reduces to n(n-1), in agreement with
the exact classification above. This dimension calculation should not
be used at zero slices without a separate singularity analysis.

The factor derivative at a zero slice illustrates why:

| Factors u,v | Rank of D(uv) | Kernel dimension |
|---|---:|---:|
| both nonzero | m+p-1 | 1 |
| u=0, v nonzero | m | p |
| u nonzero, v=0 | p | m |
| u=v=0 | 0 | m+p |

The Zariski tangent space to the rank-one cone at 0 is the full mp
space when m,p>=2, since its defining minors have no linear terms;
that does not equal the image of DPhi at (0,0).

### Exact small exceptional example

Let m=p=n=2. The unrestricted contraction kernel has dimension 4.
A rank-two record has actual fibre dimension 2. The zero-record fibre is

    {(S,-S) : rank S<=1},

which has dimension 3, and is singular at (0,0). A rank-one record may
have a reducible fibre: taking M=diag(1,0) and
S=[[a,b],[c,d]], the conditions det S=det(M-S)=0 reduce to

    d=0, bc=0.

This is the union of the two affine planes (b=d=0) and (c=d=0).
Thus neither the ambient kernel dimension nor one generic dimension
classifies every actual collision fibre.

## 5. Weighted dynamics: exact closure test

For known weights w_j in K, let

    E_w(T)_j=w_j T_j.

This preserves S, including weights equal to zero. Define code by
kappa(T)=kappa(U). The code is forward invariant under E_w if and only
if all w_j are equal (when m,p>0). For the empty or singleton index
set the pairwise equality condition is vacuous, as it should be.

Sufficiency: if all weights equal c, kappa(E_w T)=c kappa(T).
Necessity: fix different indices j,k and a rank-one matrix Q with some
entry equal to 1. Let T have Q in slice j, -Q in slice k, zeros elsewhere.
Then kappa(T)=kappa(0)=0, while

    kappa(E_w T)=(w_j-w_k)Q.

Forward invariance forces w_j=w_k. This proof works in characteristic 2
as well: -Q=Q there, but cancellation and the difference test remain valid.

This is a precise link between the two observations in the user task:
a one-step record partition does not necessarily support autonomous
record dynamics, even on the algebraically realizable tensor space.

### Concrete full-rank shear example

For m=p=n=2, let A=I, B=I and
G(t)=[[1,t],[0,1]], G(t)^-1=[[1,-t],[0,1]]. Its slices are

    T_1(t)=[[1,-t],[0,0]],
    T_2(t)=[[0,t],[0,1]].

Their sum is I for every t. After weighted evolution,

    kappa(E_w T(t))
      = [[w_1, t(w_2-w_1)], [0,w_2]].

Two different t values separate at the next record if the weights differ.
This is a family of distinct admissible tensors, not merely different
factor descriptions of one tensor.

## 6. General finite-history observation

At time t>=0 the record is

    H_t(T)=sum_j w_j^t T_j.

If the n weights are pairwise distinct, the Vandermonde matrix on times
0,...,n-1 is invertible. Apply its inverse independently at each matrix
entry to reconstruct every T_j. This is valid for every ambient tensor,
so also for every admissible tensor, in any characteristic. A zero weight
is allowed; w^0=1, and the determinant uses only nonzero pairwise
differences. Over F_q, pairwise distinct weights imply n<=q.

If the distinct weight values are lambda_1,...,lambda_r, put
S_a(T)=sum_{j:w_j=lambda_a} T_j. Then

    H_t(T)=sum_a lambda_a^t S_a(T).

The first r records determine all S_a. Equality of all histories is
therefore equivalent to equality of those weight-class aggregates.
The ambient linear history kernel has dimension mp(n-r), but its
intersection with S is generally nonlinear.

The first n records are a sufficient bound, not a necessity claim on S;
the rank-one constraints can give a stronger identifiability theorem.

### Exact finite-history recurrence

Let P(z)=product_a(z-lambda_a)=z^r+sum_{k<r} c_k z^k, where the r values
lambda_a are the distinct weights. Then, without any rank assumption,

    H_(t+r) + sum_{k<r} c_k H_(t+k) = 0.

Indeed the left side is sum_j w_j^t P(w_j) T_j, which is zero because
every w_j is a root of P. Thus the first r matrix records determine all
later records, even when a single record fails the closure test. Repeated
and zero weights are allowed. For r=0 the inner index is empty and every
record is zero. This is a mathematical proof here, not a Lean declaration
in the current contribution.

## 7. TWO records suffice at full inner rank

### Theorem

Let n<=min(m,p), T=Phi(A,B), U=Phi(A',B'), and rank M=n where

    M=kappa(T)=kappa(U).

If the weights w_j are pairwise distinct and

    N=kappa(E_w T)=kappa(E_w U),

then T=U. This holds over any field, including finite fields and any
characteristic, and allows a weight equal to zero.

### Short proof by the factor gauge

Put D=diag(w). By the exact factorization theorem there is a unique
G in GL_n with A'=AG, B'=G^-1 B. Equality of second records says

    A D B = A G D G^-1 B.

Injectivity of A and surjectivity of B allow cancellation on the left
and right, so D=G D G^-1 and DG=GD. Entrywise this is

    (w_i-w_j)G_ij=0.

Distinctness gives G_ij=0 for i!=j. Thus G is invertible diagonal,
which changes no outer-product slice. Hence T=U.

### Intrinsic reconstruction from M,N

Let V=im M, an n-dimensional subspace of K^m. Define an endomorphism
L:V->V by

    L(Mx)=Nx.

This is well-defined because ker M=ker B and N=A D B, so
ker M is contained in ker N; N also has image inside im A=V. Under
the isomorphism A:K^n->V, L=A D A^-1. Therefore the labelled spectral
projector corresponding to w_j is

    P_j(L) = product_{k!=j} (L-w_k I_V)/(w_j-w_k),

and the actual slice is recovered by

    T_j = P_j(L) M.

No numerical eigensolver or extra sampled times are required for the
identity. The polynomial can have high degree; the claim concerns
information/identifiability, not an arithmetic operation bound or noise
robustness. For a square invertible M one can use L=N M^-1 directly.
For rectangular M, choose any generalized inverse Q with M Q M=M;
then B Q A=I_n, and NQ restricted to V equals L. All projectors are
intrinsic on V and independent of the choice of Q.

### Repeated weights: exact residual ambiguity

Suppose weight value lambda_a occurs n_a times, with sum_a n_a=n.
The same proof shows equal first and second records exactly when the
mixing matrix G commutes with D. Its centralizer in GL_n is the block
product of GL_{n_a}, indexed by equal-weight classes. Actual tensor
ambiguity is therefore

    Z_GL_n(D)/T_n = (product_a GL_{n_a})/T_n,

again a right-coset homogeneous space, with dimension

    sum_a n_a^2 - n = sum_a n_a(n_a-1).

Over F_q the exact number is

    (product_a |GL_{n_a}(F_q)|)/(q-1)^n.

Each block aggregate is uniquely reconstructed as P_a(L)M with the
Lagrange projector over the r distinct values. For an initially full-rank tensor, every later record satisfies H_t=L^t M
on the original V=im M, so M,N determine the entire future history. If
a weight is zero, later states can leave the full-rank stratum; the
formula still holds on the original V. Nonzero weights preserve the stratum. For pairwise distinct weights n_a=1, the residual
space is a point, proving two-record identifiability. For one repeated
weight n_1=n, it is the original GL_n/T_n fibre.

## 8. Formalization status and remaining targets

The main algebraic results have been implemented in the companion Lean
modules. In particular, the two-record theorem uses the direct
one-sided-inverse argument in Section 10; no supplied GL_n element or
formal algebraic geometry is required. The README and VERIFICATION.md
identify the compiled declarations and their audits.

Further formalization targets, proved mathematically above but not
implemented here, are:

1. The GL_n/diagonal-torus bijection of full-rank tensor fibres and its
   finite-field cardinality.
2. The algebraic or manifold dimensions and the tangent-rank calculation.
   These must not be expressed as finrank of an arbitrary subtype S.
3. The repeated-weight centralizer classification.
4. Intrinsic spectral reconstruction with polynomial functional calculus
   on End(V), and the finite-history recurrence below.

Equality of tensors, equality of factors up to gauge, equality of
instantaneous records, and equality of future histories are distinct
relations. Each formalization must retain that distinction.

## 9. Position relative to existing mathematics

The product-fibre GL_n action and fixed-rank quotient geometry are
standard. A useful primary source is:

P.-A. Absil, L. Amodei, G. Meyer, *Two Newton methods on the manifold
of fixed-rank matrices endowed with Riemannian quotient geometries*,
arXiv:1209.0068, https://arxiv.org/pdf/1209.0068.
Equation (6), printed p2, gives the GL factorization fibre. Section 2,
printed p3, gives the differential/submersion and its dimension.

Two-record identification is the known-weight specialization of the
simultaneous-diagonalization/matrix-pencil principle. Primary exposition:

M. Janzamin, R. Ge, J. Kossaifi, A. Anandkumar, *Spectral Learning on
Matrices and Tensors*, Foundations and Trends in Machine Learning 12
(2019), 393-536, arXiv:2004.07984,
https://arxiv.org/pdf/2004.07984, Section 3.6, Theorem 3.9,
printed pp64-66 (PDF pp67-69).

These results substantially strengthen the pulse module's mathematical
interface. They do not by themselves prove a new physics law, a
computational lower bound, or the nine-fourths/H1 hypothesis. The value
here is an exact bridge from constrained path geometry to dynamical
closure and recoverability, with checkable assumptions.

## 10. Review of the stronger cancellation proof now implemented

The implemented Lean theorem improves the proof route in Section 8.
It needs only a left inverse L of A and a right inverse R of the alternative
right factor B' (write C=A', D=B'). Define G=B R. From AB=CD get

    A G=A B R=C D R=C.

Multiply AB=CD=A G D by L to get B=G D. Equal weighted records give,
after left multiplication by L and right multiplication by R,

    D_w G=G D_w.

Distinct weights imply G is diagonal. Now for each slice j,

    C_j D_j = A_j G_jj D_j = A_j B_j.

This does not require showing G invertible. Under rank(AB)=n, A has a
left inverse and D has a right inverse, so the desired full-rank theorem
follows. The standalone one-sided-inverse statement is strictly more general
and has no circular rank assumption.

## 11. Sharp boundary examples for the two-record theorem

### Repeated weights, even with full first-record rank

For n=m=p=2 use the shear family from Section 5. If w_1=w_2=c, every
history is H_t=c^t I, independent of the shear parameter. Thus full rank
alone cannot recover the individual labelled slices. The exact remaining
ambiguity is the repeated-weight centralizer quotient in Section 7.

### Rank deficiency, even with distinct weights and nonzero slices

For n=m=p=3 over Q, let Q0=E11 and w=(0,1,2). Take

    U=(Q0,Q0,Q0),  T=(2Q0,-Q0,2Q0).

Every slice in both tensors is nonzero of rank one. Nevertheless

    H_0(T)=H_0(U)=3Q0,
    H_1(T)=H_1(U)=3Q0,
    H_2(T)=7Q0 != 5Q0=H_2(U).

The first record has rank 1, below the inner width 3. This is a genuine
counterexample to dropping full rank from the two-record statement, without
using zero slices or two differently scaled factorizations of one tensor.
For n=1 or n=2, two records already suffice on the ambient space by
Vandermonde, so full rank is a sufficient condition, not a generally
necessary condition.

More generally, for any three distinct weights alpha,beta,gamma, the
coefficient vector

    (beta-gamma, gamma-alpha, alpha-beta)

has zero zeroth and first weighted sums. Multiplying it by any fixed
nonzero rank-one Q0 gives a nontrivial admissible ambiguity invisible for
two records. The third weighted sum is a signed product of the three
pairwise differences and is nonzero. This works in every field containing
three distinct elements.

### Unknown weight labels

If w and the ordered slice labels are both unknown, every simultaneous
permutation of weights and slices preserves the entire history. Example:
T=(E11,E22), w=(0,1) and T'=(E22,E11), w'=(1,0) have identical histories.
Thus the theorem's known weights identify the ordering. On the full-rank
stratum, unknown but distinct weights may still be recovered as the
spectrum of L, and the corresponding slices as *unordered* eigencomponents;
unknown weights do not imply that all recovery is impossible.

### Topological and numerical limits

The equalities above are exact over fields. They do not assert numerical
stability when weights nearly coincide or the full-rank factors approach
rank deficiency. These are two matrix observations, each with m*p field entries; this
is not a two-scalar or two-bit recovery statement. These qualifications prevent the
identifiability theorem from becoming an unsupported complexity claim.
