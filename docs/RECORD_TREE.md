# When can an oscillator gap measure a record?

A link that copies a sign correctly 80% of the time can sustain two opposite responses to aligned boundaries. At the same reliability, the best observer of a distant, freely generated boundary loses the initial sign. **Order alone is insufficient for a readable memory.**

The [phase test](#what-happens-to-phase) distinguishes a readable measurement from a random phase flip even when the averaged outputs coincide.

The [Lean development](../lean/mathlib/Unification/Spine/RecordTree.lean) connects the distinction to the [node and link spectrum](GRAVITY_RECORD.md#before-assigning-directions). At one layer, two independent requirements select the same normalisation. One fixes a common coefficient in the oscillator spectrum. The other asks that updating a pair of likelihood weights preserve some nondegenerate quadratic. Their agreement has a precise limitation at later layers.

[Channel selection](CHANNEL_SELECTION.md) gives conditions under which the two intensity sums can be derived from a larger set of modes. It also bounds the error from using a finite set of probe settings. Access to coherent relative phase is an additional requirement.

## What is given?

A fair binary preparation produces two reports, each of which can produce two more. A link transmits the parent sign with probability $p=(1+q)/2$ for $0<q<1$. Subtrees are independent given their parent. The signs could label opposite phases. The tree, its preparation and its conditional probabilities are inputs. Depth counts comparisons. There are no coordinates or step durations.

The finite joint probability of a sign assignment is $\frac12\prod_{\{i,j\}}\frac{1+q s_i s_j}{2}$, with one factor per edge. Choosing a root specifies which sign we want to recover. The product itself is invariant under changing that choice or flipping all signs. The Lean object is the recursively defined law of the magnitude of posterior bias. The full leaf likelihoods are checked separately by enumeration.

## Two questions about the same links

| Experiment | What survives as depth grows? | Condition on link accuracy |
|---|---|---|
| Force all boundary signs to agree | A nonzero response at the root | $p>3/4$ |
| Generate the signs freely and estimate the root from one distant layer | An advantage over a coin toss bounded away from zero | $p>(1+1/\sqrt{2})/2$, about 85.36% |
| Use one fresh, conditionally independent tree at each depth with the same hidden sign | The probability of error tends to zero as reports accumulate | $p\ge(1+1/\sqrt{2})/2$ |

The first two thresholds are established results for the binary tree. See [Evans, Kenyon, Peres and Schulman](https://www.cs.ubc.ca/~will/papers/noisytrees.pdf) and [Pemantle and Peres](https://arxiv.org/abs/math/0503137). The third row specifies a different observation protocol.

With all boundary signs positive, the response starts at 1 and iterates $x\mapsto 2qx/(1+q^2x^2)$. The positive limiting value when $2q>1$ is $\sqrt{2q-1}/q$. Flipping every sign reflects it. For $q=3/5$ this gives $\pm\sqrt{5}/3$. No spontaneous choice on a finite tree is required.

For free reports let $x$ denote the absolute posterior bias, twice the conditional probability of a correct optimal guess minus one. Given two child reliabilities $x,y$, set $a=qx$ and $b=qy$. Agreement has probability $(1+ab)/2$ and gives reliability $(a+b)/(1+ab)$. Disagreement has probability $(1-ab)/2$ and gives $|a-b|/(1-ab)$. Write $I_n=\mathbb E x^2$ and $t=q^2 I_n$. The exact update gives

$$
\max(t,2t-2t^2)\le I_{n+1}\le 2t-t^2.
$$

Since $I_n\le\mathbb E x\le\sqrt{I_n}$, the second moment detects a persistent guessing advantage. It tends to zero for $2q^2\le1$ and is at least $q^2-1/2$ for $2q^2>1$. At equality $1/(n+1)\le I_n\le4/(n+4)$. See `order_limit`, `separation`, `moment_step`, `decay`, `survives` and `critical`.

## Why do square roots enter?

Assume each mutually exclusive outcome contributes a nonnegative symmetric term $w(u,v)$ to an overlap, where $u,v$ are its probabilities given the two preparations. A blind outcome contributes $w(t,t)=t$ and one exclusive to a preparation contributes $w(t,0)=0$. Require the **total** overlap to multiply when a three-outcome experiment is paired with an independent copy whose preparation labels are exchanged.

Consider probability vectors $(u,1-u,0)$ and $(v,0,1-v)$. Only the first outcome is shared. In the paired experiment only the first-first outcome is shared, with probability $uv$ under either preparation. Therefore $w(u,v)^2=uv$. These conditions select $w(u,v)=\sqrt{uv}$ on probabilities. The rule $\min(u,v)$ fails the paired test. This characterises the classical Bhattacharyya coefficient under the stated conditions. It supplies no quantum postulate. See `forced_cross`, `mirror_sqrt` and `min_control`.

For conditional likelihoods $P_i,Q_i$ the overlap is $Z=\sum_i\sqrt{P_iQ_i}=\mathbb E\sqrt{1-x^2}$. The optimal equal-prior error $e=\sum_i\min(P_i,Q_i)/2$ obeys $Z^2/4\le e\le Z/2$ by `risk_bounds`. At any noisy depth $n\ge1$, `overlap_step` and `noise_floor` give

$$
Z_n=\left(\mathbb E_{n-1}\sqrt{1-q^2x^2}\right)^2\ge 1-q^2=Z_1.
$$

Even the whole distant layer cannot outperform the first two reports in overlap. In particular a single tree has a positive error floor for every fixed $q<1$.

## When the network uses the comparison

Assume the power of comparing amplitudes $a,b$ is $a^2+b^2-2Zab$. This normalised quadratic and the decision to average power are physical modelling choices. The previous calculation fixes its cross term within the stated class. The effective gains satisfy $u^2+v^2=1$ and $2uv=Z$. The network identity becomes

$$
E^2=D+\tfrac12 Z R,\qquad D=(u-v)^2=1-Z,\qquad I/2\le D\le I.
$$

Here $R$ is the dimensionless roughness of the node pattern. On every finite network of positive total weight, $D$ is the minimum **node-visible** squared label. Pure link modes are excluded. The minimum stays uniformly positive through arbitrarily many layers exactly in the reconstruction regime. Exchanging sign labels leaves it unchanged. An uncoupled readout can use equal gains and stay gapless in the presence of information. See `forced_response`, `gap`, `sandwich`, `sign_blind` and `disconnected`.

Different raw gaps give different coefficients of $R$. To impose a common coefficient $1/2$ on the same graph, rescale both gains by $r>0$. Then

$$
r^2=1/Z,\qquad E_{\rm scaled}^2=M^2+R/2,\qquad M^2=Z^{-1}-1.
$$

This calibration is additional. A common physical propagation speed would also require an interpretation of roughness and frequency. At depth one, $M_1^2=q^2/(1-q^2)$. For supplied equilibrium weights $\exp(\pm K)$, $q=\tanh K$ and $M_1^2=\sinh^2 K$. Order requires $M_1^2>1/3$ and reconstruction requires $M_1^2>1$ in these units. The link coupling $K$ remains an input. See `common_slope`, `calibration`, `diagnose` and `thermal_link`.

## The same scale from a likelihood update

Take two nonnegative likelihood weights $X,Y$. A positive report multiplies them by $r(1+q)$ and $r(1-q)$. Odds determine the ratio of these factors, leaving the positive common scale $r$ free. Ask whether **any** homogeneous quadratic $AX^2+2BXY+CY^2$ with $AC-B^2\ne0$ is invariant for all nonnegative inputs.

The two axis tests and the input $(1,1)$ force $A=C=0$ and $r^2(1-q^2)=1$. Conversely this choice preserves every multiple of $XY$. The scale agrees exactly with the one selected by the **two-report** oscillator calibration at the first layer. In sum and difference coordinates $U=X+Y$, $V=X-Y$,

$$
\begin{pmatrix} U'\\ V'\end{pmatrix}
=r\begin{pmatrix}1&q\\q&1\end{pmatrix}
\begin{pmatrix}U\\V\end{pmatrix},\qquad
U'^2-V'^2=U^2-V^2=4XY,\qquad (rq)^2=M_1^2.
$$

This is a $1+1$ Lorentz boost on likelihood weights. Its signed rapidity for $q=\tanh K$ is $K$. A negative report reverses the boost. Ordinary posterior normalisation to $U=1$ discards the scale. Prior work includes [Jordan and Korotkov, section on Lorentz transformations](https://arxiv.org/pdf/cond-mat/0606676), which relates quantum measurement updates to boosts. Here `filter_geometry` and `filter_boost` identify the calibration shared by the binary filter and the graph. Interpreting $U,V$ as physical coordinates would require additional evidence.

**A failure and its precise repair.** A deeper child can send reliability $x=0$ after disagreement or $x>0$ after agreement. With the original weights a single $r$ cannot satisfy $r^2(1-q^2x^2)=1$ for both. To keep the same odds one can divide both likelihood factors by a shared positive weight $w(x)$. Require $\mathbb E w=1$ under the child law and preservation for every $x\in[0,1]$. Then `unique_reference` gives the only choice on that interval,

$$
w(x)=r\sqrt{1-q^2x^2},\qquad
r=\frac{1}{\mathbb E\sqrt{1-q^2x^2}}=\frac1{\sqrt{Z_n}}.
$$

This is a change of reference measure. A physical mechanism realising that weighting, or a reason to preserve this quadratic in the first place, is still needed.

## What happens to phase?

The [two-channel extension](../lean/mathlib/Unification/Spine/PhaseRecord.lean) gives a way to test the comparison rule. Consider a link correct 80% of the time, so $q=0.6$. A positive diagonal measurement with its outcome ignored and an input-independent random phase flip produce exactly the same average output for every input. They give different statistics when the outcome is retained.

| Test at the first layer | Positive diagonal measurement | Independent phase flip |
|---|---|---|
| Fraction of initial coherence power left, for a coherent input | 0.64 | 0.64 |
| Probability of flipping phase in the control model | — | 0.10 |
| Change in positive-label frequency when switching between pure channels | $0.8-0.2=0.6$ | 0 |

One can test this prediction by first measuring interference on a coherent input, then alternating unit intensity in the first and second channels and counting positive tags. This is an analytic control with numerical checks. No experimental data were used.

### Which quadratic survives?

For two complex oscillator outputs $a,b$, use the four Stokes coordinates

$$
t=|a|^2+|b|^2,\quad x=|a|^2-|b|^2,\quad
y+iz=2\bar a b.
$$

Add intensities and cross terms across incoherent contributions. A quarter turn on the second amplitude acts on $(x,y,z)$ as $(x,-z,y)$. Balanced addition and subtraction act as $(y,x,-z)$. Both leave $t$ fixed. The proof starts with all ten coefficients of a homogeneous real quadratic on this span. Eight probes under those two operations leave exactly $A t^2+B(x^2+y^2+z^2)$. The sign is still undetermined.

Require in addition that the calibrated positive-outcome update preserve the value at the single balanced input $(1,0,0,0)$. Its image is $(r,rq,0,0)$ with $r^2(1-q^2)=1$. Since $q>0$, $B=-A$. Conversely, all three operations preserve

$$
Q=t^2-x^2-y^2-z^2.
$$

See `optics`, `isotropic`, `unique_quadratic` and `invariant`. $Q$ equals four times the determinant of the coherency matrix in this convention. A pure input has $Q=0$. Two complex channels and the specified operations are supplied. This identifies a quadratic on records up to scale, leaving open the physical origin of the two channels and the interpretation as spacetime. The Stokes geometry is classical. See [Han, Kim and Noz](https://arxiv.org/abs/physics/9707016).

### Exactly how much coherence disappears?

For one child with absolute posterior bias $x_{\rm child}$ and transmitted reliability $s=qx_{\rm child}$, multiply the two complex amplitudes by $\sqrt{(1+s)/2}$ and $\sqrt{(1-s)/2}$. Exchange them for the negative outcome. These are unnormalised branches. For the first layer the positive branch recovers the invariant map above only after multiplying its four coordinates by $2r$. Summing the two branches instead preserves the two intensity coordinates and multiplies both coherence coordinates by $\sqrt{1-s^2}$.

Averaging over the child reliabilities gives visibility $b=\mathbb E\sqrt{1-s^2}$. The parent comparison uses **two independent copies** of that child experiment, so $Z_n=b^2$. For coherence power $C=y^2+z^2$, `loss` gives the exact identity

$$
Q_{\rm out}-Q_{\rm in}=C_{\rm in}-C_{\rm out}
=D_n C_{\rm in}=M_n^2 C_{\rm out}.
$$

For the control, leave the input alone with probability $(1+b)/2$ and apply a half turn otherwise. This input-independent coin reproduces the entire unread map. Its own label gives no information about the input. The positive measurement tag has rate difference $S=q\,\mathbb E x_{\rm child}$ for the two pure channels, with fair tie breaking. Lean proves

$$
0<S,\qquad S^2\le D_n\le S(2-S)
$$

at every finite noisy layer. The two bounds follow from the unit circle relation $s^2+(\sqrt{1-s^2})^2=1$ before averaging. A positive coherence loss with $S=0$ rules out this tagged detector when labels are retained faithfully. The unread output alone cannot identify its cause. See `diagonal`, `retained`, `forgotten`, `phase_control`, `tagged` and `visibility_bounds`. Related background includes [Wilde’s discussion of a forgotten measurement](https://arxiv.org/pdf/1106.1445#page=174) on dephasing.

## Evidence, clocks and the horizon budget

A nonnegative reading depending only on positive overlap and adding for all independent products must be $-k\log Z$ with $k\ge0$. In units $k=1$ this gives $T=\log(1+M^2)$. The older [exponential pointer law](GRAVITY_RECORD.md#from-the-gap-to-a-readable-record) assumes an additive squared strength. Here $F=Z^2=(1-D)^2$ does not multiply when raw squared gaps $D$ are added. These calibrations cannot be identified. See `additive_reading`, `incompatible` and `shared`.

For independent trees at depths $1,\ldots,N$, all conditioned on the same hidden sign, the joint overlap is $\prod_{n=1}^N Z_n$. The score at depth $n$ lies between $I_n/2$ and $I_n/(1-q^2)$. Below the threshold the sum converges. At equality every individual gap vanishes but the scores have a divergent harmonic lower bound. At and above the threshold the product tends to zero. The error bounds then imply arbitrarily accurate inference. Fresh trees cost exponentially many boundary reports in the maximum depth. The information about the sign is still at most one bit.

Copying a report, or retaining it and appending a later layer generated solely from it, leaves the overlap unchanged. The score measures discriminability and is independent of the order of the experiments. It cannot supply temporal order, a proper duration, or irreversible registration on its own. See `independent`, `nested`, `score_cap`, `critical_witness` and `pooled_threshold`. In Lean, `score L n` starts at depth $n+1$.

The [spine](../lean/mathlib/Unification/Spine/Resolution.lean) tests an extra identification in Planck units. Assign the whole Schwarzschild mass to the scaled gap, impose a registrar at $k_BT=1/(8\pi M)$, a heat budget $M/2$, and enough cells to resolve the given flow. Write $H=\mathrm{Re}^{9/4}\log 2/(4\pi)$. Then `tree_resolution` and `tree_link_bound` require

$$
\log(1+H)\le -\log Z_n\le-\log(1-q^2),\qquad H(1-q^2)\le q^2.
$$

At or below the reconstruction threshold, `tree_obstruction` rules out resolving a fixed positive target from sufficiently deep single layers under those premises, even with a new registrar at each depth. For the positive diagonal instrument, `phase_resolution` also requires $(1+H)C_{\rm out}\le C_{\rm in}$ after ignoring a single child outcome. These are necessary bounds within a proposed calibration. They give no derivation of horizon physics, a spacetime dimension, Einstein dynamics or an obstruction to a Navier–Stokes theorem.

## Reproduction

Run `python3 -B checks/verify_record_tree.py` from the repository root. The [check](../checks/verify_record_tree.py) generates ordered leaf likelihoods by integer recursion, independent of the compressed update. It compares exact posterior laws at four depths for four correlations, including all 65,536 words at depth four for each. Floating-point checks cover the overlap, the four modes of a weighted path, reference weights, likelihood transformations, composition controls, complex amplitude filtering and tagged outcome rates. The threshold at irrational $q=1/\sqrt2$ is proved symbolically.

| $q$ | Accuracy | Aligned response at depth 4 | $I_4$ | Raw squared gap $D_4$ | Independent product through depth 4 |
|---|---|---|---|---|---|
| 0.4 | 70% | 0.307272 | 0.008518 | 0.004284 | 0.788310 |
| 0.6 | 80% | 0.777999 | 0.141628 | 0.077223 | 0.418382 |
| 0.7 | 85% | 0.906134 | 0.333674 | 0.202937 | 0.202302 |
| 0.8 | 90% | 0.968358 | 0.594522 | 0.422107 | 0.054004 |
