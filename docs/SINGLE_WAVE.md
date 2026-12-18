# Can one Fourier mode carry each matrix entry?

This is a research note accompanying the [resolved-side comparison](RESOLVED_SIDE.md).
The finite counting argument is in [Lean](../lean/mathlib/Whole/WaveCollisions.lean).
The application to polarized ordered advection below is a mathematical
argument for review. Its lattice and incidence estimates have not been
formalized.

## Placement and selection

Use three signed wavevector tables $p_{ij},q_{jk},r_{ki}$ in the integer
cube $[-K,K]^3$ with $K\ge 1$. An output test at frequency $-r$ gives
the signed convention $p+q+r=0$. Each of the three legs uses one
fixed mode and one nonzero vector at that mode per matrix entry.
Work over the complex numbers with bilinear pairings. The three families
are each linearly independent. In particular there are at most three
labels of a given leg at any wave, including the zero wave.

Allow the three tables of vectors to be multiplied by nonzero constants
and individual powers of a positive parameter $t\to0$. Every desired
cycle $(ij,jk,ki)$ survives with nonzero coefficient. Thus its waves
sum to zero and its three powers sum to zero. Any other closed triple
whose coefficient is nonzero must have **positive** total power.
This last condition is `Suppressed` in Lean. A single fixed triple
of matrix-entry labels evaluates a single trilinear coefficient, even
when some other label uses the same wave. Allowing multiple modes per
entry would allow cancellations within that coefficient.

## The checked count

Fix a reference index $o$. Give each desired triple $x=(i,j,k)$ the tag

$$
s(x)=p_{io}+q_{jo}-q_{ok}.
$$

For $y=(i',j',k')$, the sum of the waves on the mixed edges
$(ij',jk',ki')$ is exactly $s(x)-s(y)$. This follows by subtracting
desired cycle identities. The same calculation works for the powers.

If two distinct triples have the same wave tag, the mixed edges close
in **both** orientations. They are off-cycle since at least one of the
three indices changes. The two total powers are opposites, so at
least one of those two coefficients must already vanish. The mixed
edges specify both triples and their order. Each zero can therefore
account for at most two ordered collisions.

Every tag difference is a sum of three waves. Reducing tags modulo
$3K+1$ in each coordinate preserves their equality. Cauchy–Schwarz on
the sizes of the tag classes, followed by the collision count, gives

$$
\frac{n^6}{(3K+1)^3}\le \#\{(x,y):s(x)=s(y)\}\le n^3+2Z,
$$

where $Z$ counts closed off-cycle **label** triples with zero coefficient
before weighting. This is `cube_packing`. If $Z=0$, the side bound is
$n\le3K+1$ (`side_le_of_no_zeros`). Compare the use of distinct
products in [Cohn and Umans](https://arxiv.org/abs/math/0307321).
The zero count here lets us ask how many accidental closures a physical
coefficient could eliminate.

## A positive example

Take $p=(i,-j,0)$, $q=(0,j',-k)$ and test the output $(i',0,-k')$.
Closure selects exactly $i=i'$, $j=j'$ and $k=k'$. Use input polarizations
$e_3,e_1$ and transverse output test $(k',0,i')$. The ordered coefficient,
apart from the common Fourier factor, is $-k^2$. The coefficient for the
sum of both orders is $i^2-k^2$. Using $1\le i,j\le n$ and
$n<k\le 2n$ keeps both nonzero at cutoff $2n$. The decoder can divide
by that output factor. Thus the linear-in-cutoff scale is attainable
in the complexified model. This uses neither Hermitian pairing of
opposite modes nor a claim of dynamical reachability.

## Allowing polarization zeros in ordered advection

For **ordered** advection, write $a_p,b_q,c_r$ for the chosen vectors,
with label dependence understood. Require all to be transverse to
their respective waves, including the output test. Testing against
$c_r$ removes the Leray projector. On a closed triple, the coefficient
up to a nonzero constant is

$$
(a_p\cdot q)(b_q\cdot c_r).
$$

The following estimate concerns this product. Set $N=n^2$. All constants
below are independent of the choice of vectors and labels.

1. **First factor.** Fix a first label. The nonzero vector $a_p$ cuts
   out at most $(2K+1)^2$ possible integer waves $q$ since two coordinates
   determine the third. Each such wave has at most three second labels.
   Closure fixes $r$ and hence at most three third labels. This contributes
   $O(NK^2)$ possible zeros.
2. **Repeated directions.** Group second labels by the complex projective
   direction of $b_q$, and third labels separately by that of $c_r$.
   If the waves in a group are collinear, there are $O(K)$ labels.
   Otherwise two independent integer waves have a nonzero integer cross
   product. Transversality forces the vector direction to be that of
   their primitive integer normal $d$. Put $D=\|d\|_\infty$.
3. **Lattice count.** Such a direction has $O(K^2/D+K)$ labels.
   Permute coordinates so $|d_3|=D$ and put $g=\gcd(d_1,D)$.
   In $d\cdot q=0$, primitivity forces $g\mid q_2$. For each
   admissible $q_2$, the first coordinate lies in a single class modulo
   $D/g$ and the last is fixed. The count is bounded by a constant times
   $(1+K/g)(1+Kg/D)$, which gives the estimate.
4. **Remove frequent directions on both sides.** For $1\le L\le K$,
   remove groups with $D\le L$. There are $O(D^2)$ possible normals
   at height $D$. Summation removes $O(K^2L^2+KL^3)=O(K^2L^2)$ labels
   on each side. Pairs involving a removed label contribute at most
   $O(NK^2L^2)$ zeros since $q,r$ fix $p$. Every remaining direction
   has multiplicity at most $M=O(K^2/L)$, including collinear groups.
5. **Remaining incidences.** For each remaining second label let $d_b$
   count orthogonal third labels. In $\sum_b d_b^2$, a pair of
   nonparallel third vectors determines one projective direction for
   $b$, hence at most $M$ choices of label. There are at most $NM$
   ordered parallel pairs, each allowing at most $N$ choices.
   Thus $\sum_b d_b^2\le2MN^2$ and $\sum_b d_b\le\sqrt{2M}N^{3/2}$.
   For each incident pair, closure again fixes the remaining wave.

Combining these estimates with the checked count gives

$$
n^6/K^3\ \lesssim\ n^3+n^2K^2L^2+n^3K/\sqrt L.
$$

With $L=K^{1/8}$, bounding by three times the largest term gives
$n=O(K^{21/16})$. At $K=O(R^{3/4})$ this is $O(R^{63/64})$,
strictly below logarithmic side exponent one.

**Scope.** This last bound uses a full set of desired cycles, fixed
polarizations, transverse tests and one mode per label. The symmetric
vertex adds a second ordered coefficient which can cancel the first.
The product-zero argument does not control that cancellation. The bound
also leaves open sparse targets, packets, parameter-dependent changes
of direction, and more general linear maps. The unrestricted
[real symmetric vertex theorem](../lean/omega-bridge/ResolvedSide.lean)
and this restricted calculation concern different classes of encoders.
