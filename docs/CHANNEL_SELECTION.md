# When do many oscillator modes reduce to two readings?

Start with an arbitrary set of independently weighted modes. Under the two conditions below, every active mode enters exactly one of two nonnegative weighted sums. Their product reproduces the complete pair response. The index set may be infinite. An exact readout of the square root of that product needs unbounded probe range. A finite detector has a sharp approximation limit.

The [Lean module](../lean/mathlib/Unification/Spine/ChannelSelection.lean) proves these statements for a specific measurement model. It obtains two **intensity sums**. Representing them by coherent complex amplitudes, measuring relative phase and identifying an interval with spacetime remain physical hypotheses.

A [finite oscillator interaction](PHASE_ALIGNMENT.md) supplies both hypotheses in the limit for a centred ensemble with unequal principal powers. With a nonzero initial phase current, exact gain symmetry fails at every finite step, even when every pair passes a fixed tolerance test.

## Two conditions that can fail

Let $K_{ij}$ be a symmetric nonnegative pair response with $K_{ii}=0$. For nonnegative intensities $x$ of finite support, assign the score

$$
W(x)=\tfrac12\sum_{i,j}K_{ij}x_i x_j.
$$

This assumes a pairwise law and zero response to a single mode. It uses no positions, dimensionality, clock or background metric.

1. **One symmetry of the readout.** Some positive gain change $x_i\mapsto g_i x_i$ leaves every pair response unchanged. At least one amplified mode $a$ participates in a nonzero comparison with $b$. The gain vector is given without grouping the modes.
2. **One common set of probes.** Each probe $p$ gives a nonnegative additive reading $\sum c_{pi} x_i$. The infimum over the same probes is $\sqrt{W(x)}$. The proof only asks for this on two inputs $s e_i+t e_j$ and on their sums with $e_k+e_l$. An infimum need not be attained.

The second condition is strong. It implies that pooling two records cannot lower their joint score's square root below the sum of their separate minima. It is an assumption about registration. It does not follow from oscillator interactions or energy conservation alone.

## What forces the grouping?

For $K_{ij}>0$, gain invariance gives $g_i g_j=1$. For a common set of probes, add the lower bounds for the two records before minimising. With $u=K_{ik}+K_{il}$ and $v=K_{jk}+K_{jl}$ this gives

$$
4stK_{ij}K_{kl}\le(su+tv)^2 \quad(s,t\ge0).
$$

Optimising $s,t$ yields a test on four indices,

$$
K_{ij}K_{kl}\le(K_{ik}+K_{il})(K_{jk}+K_{jl}).
$$

For any active pair $i,j$, choose $k=a,l=b$. Both $i$ and $j$ must contact at least one reference. Neither can contact both, because $g_a\ne g_b$. Thus the only active gains are $g_a$ and $g_b=1/g_a$. A mode with an identically zero row remains unconstrained.

For the two groups set $L_i=K_{ib}$ and $R_i=K_{ia}/K_{ab}$. Applying the inequality in both pairings forces

$$
L_iR_i=0,\qquad
K_{ij}=L_iR_j+R_iL_j,\qquad
W(x)=\left(\sum_iL_ix_i\right)\left(\sum_iR_ix_i\right).
$$

A nonzero reference pair gives a nonsingular two-by-two minor. Rank one is impossible. The two weights give an exact rank-two representation, even if the individual modes are too numerous to enumerate. For an infinite input, `limit_power` requires convergence of both sums over finite subsets. It does not assume that every input has a finite reading.

Conversely, if the four-index test holds with the gain symmetry, the probes with coefficients $(r L_i+R_i/r)/2$ for $r>0$ realise the required infimum by the arithmetic–geometric mean inequality. This makes the four-index test necessary and sufficient in this setting. See `criterion`, `factor`, `not_one`, `compressed` and `realise`.

### A falsifiable comparison

After selecting the reference pair, two reference readings per mode predict all remaining pair values, without fitting them individually,

$$
K_{ij}K_{ab}=K_{ib}K_{ja}+K_{ia}K_{jb}.
$$

As a control take gains $(2,2,1/2,1/2)$, zero within-group responses, and the following cross block.

$$
\begin{pmatrix}1&1\\1&2\end{pmatrix}
$$

All gains preserve all responses. Using the three unit entries to predict the fourth gives 1, while the actual value is 2. The four-index test fails and no two-factor representation exists (`gain_only_fails`). On noisy data the exact equality needs a separate measurement-error model.

## From the sums to a candidate interval

Write $X=\sum L_ix_i$, $Y=\sum R_ix_i$. The measured gain contrast determines a binary link parameter and a scale,

$$
q=\frac{g_a-g_b}{g_a+g_b},\qquad r=\frac{g_a+g_b}{2},\qquad
r^2(1-q^2)=1.
$$

In the coordinates $t=X+Y$, $z=X-Y$, the diagonal record has $t^2-z^2=4W(x)$. Applying the gains before compression gives exactly the [binary update](RECORD_TREE.md#the-same-scale-from-a-likelihood-update) after compression. Its calibrated first squared gap is $(g_a-g_b)^2/4$. The link is a parametrisation. An experiment must establish whether it really transmits a bit with accuracy $(1+q)/2$.

Now **supply** access to two coherent complex amplitudes with quarter-turn and balanced mixing operations. A homogeneous real quadratic agreeing with $4W$ on diagonal unit samples and invariant under those two operations must be the Stokes determinant $t^2-z^2-y^2-w^2$. The probe law fixes the relative sign without separately imposing boost invariance (`coherent_extension`). The two sums do not themselves encode the two missing phase coordinates. Discarding phase leaves the same diagonal data and only a $1+1$ description.

The conditional horizon test in [Spine.channel_resolution](../lean/mathlib/Unification/Spine/Resolution.lean) gives $\mathrm{Re}^{9/4}\log 2/(4\pi)\le (g_a-g_b)^2/4$ for every depth that satisfies the earlier whole-mass, temperature, heat and resolution assumptions. This is a consistency test of those identifications.

## How well can a finite detector do?

Each exact probe obeys $c_{pi}c_{pj}\ge K_{ij}/4$. Approaching zero cost on an active mode forces unbounded cost on its partner. No finite collection can realise the exact infimum (`probe_range`, `no_finite_probes`).

There is a sharp replacement on the normalised square $0\le X,Y\le1$. Suppose a detector takes the **minimum** of $m$ nonnegative linear readings $aX+bY$. Each must upper-bound $\sqrt{XY}$, equivalently $ab\ge1/4$. For every positive setting count $m$ define

$$
B=\begin{cases}
N^2 & m=2N-1,\\
N(N+1)&m=2N.
\end{cases}
\qquad
\boxed{\epsilon_m=\frac{1}{2B}}.
$$

This is the optimal uniform absolute error. In particular, a bank of $m=2^b$ settings with a $b$-bit selector, $b\ge1$, gives $2/[m(m+2)]$. This counts the setting labels alone. It excludes the cost of implementing the readings and finding the minimum.

| Settings | Largest coefficient in the construction | Worst absolute error |
|---|---|---|
| 1 | 1/2 | 1/2 |
| 2 | 1 | 1/4 |
| 3 | 2 | 1/8 |
| 4 | 3 | 1/12 |
| 8 | 10 | 1/40 |
| 16 | 36 | 1/144 |
| 32 | 136 | 1/544 |
| 64 | 528 | 1/2112 |

**Construction.** Use $(rX+Y/r)/2$ with $r=k^2/B$, $k=1,\ldots,N$, and the reciprocal ratios. For odd counts the equal setting occurs once. For $Y\le X$ the error of setting $k$ equals

$$
\frac{(k^2\sqrt X-B\sqrt Y)^2}{2k^2 B}.
$$

The intervals $[k(k-1),k(k+1)]$ touch and cover $[0,B]$. They provide a $k$ with numerator at most $k^2 X$, including at $Y=0$. Swap inputs for $X<Y$. The setting with the smallest ratio attains the limiting error at $(1,0)$.

**Optimality.** Test $(1,s_k^2)$ and its swap with $s_k=k(k+1)/B$, $0\le k<N$. Strict improvement at the first point forces $k^2<2aB<(k+1)^2$. These intervals are disjoint. The swapped points impose the same condition on $b$. Serving both orientations would give $a,b<1/2$, contradicting $ab\ge1/4$. This accounts for at least $2N$ settings. For even counts there is one more test at $(1,1)$. Improvement there requires both $2aB>N^2$ and $2bB>N^2$, so none of the preceding settings can serve it. Strict improvement always requires more than $m$ settings, even with unlimited coefficient size.

See `safe`, `attainable`, `even_safe`, `even_attainable`, `window` and `minimax`. This theorem addresses one-sided absolute error. Other error criteria, nonlinear probes and physical noise require separate analysis.

## Independent checks and context

Run `python3 -B checks/verify_channel_selection.py`. The [checker](../checks/verify_channel_selection.py) enumerates every nonzero two-by-three cross block with integer entries from 0 through 3. All 4,095 preserve the same gain change. The four-index test agrees with direct minor tests in all cases. Exactly 231 compress and 3,864 fail. For each passing case the checker uses every possible reference pair oriented from the amplified group. It also checks the grid on rational test points and interval boundaries. These are mathematical controls, with no sampling of physical oscillators.

Relevant prior work includes [Brändén and Huh on Lorentzian polynomials](https://arxiv.org/abs/1902.03719), [Huang, Huh, Soskin and Wang on inequalities for Lorentzian matrices](https://web.math.princeton.edu/~huh/BoundedRatios.pdf), and [Han, Kim and Noz on Stokes coordinates](https://arxiv.org/abs/physics/9707016). The measured pair law and the one-sided finite-probe problem are specific modelling choices. No priority claim is made.
