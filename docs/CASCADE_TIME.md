# What one continuous pulse reveals about hidden scales

A probe at the largest scale of a forced cascade stays between −1 and 1. At the instant of a pulse, it has right derivatives of every order. **Its Taylor series diverges at every nonzero argument.** Every finite truncation is analytic, and the truncations converge uniformly on bounded time intervals. They agree with more and more derivatives at the pulse while missing this feature of the limit.

There is a way to test the dimensionality of this response without measuring derivatives. For any target size $n$ and time window $(0,2T)$, some choices of positive delays $s_i,t_j<T$ give an invertible matrix

$$
H_{ij}=y(s_i+t_j),\qquad 1\le i,j\le n.
$$

For these choices there is a positive tolerance for errors in the readings. Any model fitting within that tolerance and factoring the response through linear state coordinates needs at least $n$ of them. The tolerance and the delays depend on the target and window. No single finite experiment establishes infinity.

[Lean proofs](../lean/mathlib/Unification/CascadeTime.lean) · [Rust experiment](../rust/examples/cascade_time.rs) · [Underlying nonlinear cascade and matched control](CASCADE_RESPONSE.md)

## Which dynamics?

Take the forced quadratic shell model in the linked guide at $b=2,\ \beta=0$. Its stationary profile has finite total energy and unit flux across every cut. Perturb shell zero. The equations below govern the linearization at that profile, with $x(0)=e_0$ and one scalar reading $y(t)=x_0(t)$.

$$
\dot x_0=-x_0-x_1,\qquad
\dot x_{j+1}=2^{j+1}(2x_j-x_{j+1}-x_{j+2}),\quad j\ge0.
$$

Write $A$ for this operator. The earlier *linearization* theorem differentiates the vector field. Differentiability of the full infinite nonlinear solution map in the kick amplitude remains open here. The continuous result concerns the tangent equations themselves. No time discretization enters the proof.

## Why the response is well defined

Keep shells $0,\ldots,N-1$ and zero the rest. The finite solution is the matrix exponential applied to the pulse. A local energy inequality telescopes, giving

$$
\sum_{j<m}2^{-j}x_j(t)^2\le 1,\qquad t\ge0,
$$

for every partial sum in the limit. Lean first constructs a common limit along an ultrafilter for every coordinate and time. Each fixed row only uses neighbours, so two applications of a row bound give a cutoff-independent second derivative bound at that row. This controls the error in difference quotients and passes the equations to the limit. See *trunc_energy*, *compact_limit*, *slope_error* and *exists_solution*.

To prove that the **entire sequence** converges, let $u=x-x^{(N)}$ be the difference from a cut. Use the stronger weight $8^{-j}$ in the comparison. Completing squares leaves only the boundary term at the first omitted shell.

$$
\frac{d}{dt}\sum_{j<N}8^{-j}u_j^2
\le \frac{u_N^2}{4^{N-1}}
\le \frac{4}{2^N}.
$$

Since the initial difference vanishes, *cut_error* gives
$|u_j(t)|^2\le 8^j\,4t/2^N$ for $j<N$. In particular,

$$
\sup_{0\le t\le L}|y(t)-y_N(t)|\le 2\sqrt{L/2^N}.
$$

Thus a sufficiently deep finite model can fit the whole trace on any fixed time interval to any positive absolute tolerance. For example, 24 shells suffice for error below 0.001 up to time 4. This is a sufficient bound, which can be conservative. Every solution satisfying the stated energy bound is approached by the same cuts in every coordinate. This proves forward uniqueness in that class (*cut_limit*, *unique_forward*).

## Where analyticity fails

The derivatives at onset are the moments $m_k=(A^k e_0)_0$ (*jet*, *measured_moments*). A signal needs $N$ links to reach the first omitted shell and $N$ more to return. The first discrepancy in derivatives is exactly

$$
y^{(k)}(0^+)-y_N^{(k)}(0)=
\begin{cases}
0 & k<2N,\\
(-2)^N 2^{N^2} & k=2N.
\end{cases}
$$

This is *onset*. The large discrepancy alone would not prove that the infinite Taylor series diverges. The proof also rules out cancellations in its coefficients.

1. Suppose the Taylor terms were bounded at some $z\ne0$. For $i\le 2n$, the bound $i!\le(2n)^i$ gives $|m_i|\le C(Cn)^i$ with $C$ independent of $n$.
2. The equations recover an adjacent hidden coordinate from the previous two and a derivative. With $L=Cn$, *recover_bound* gives $|(A^i e_0)_j|\le C L^i(4L)^j$ for $i+j\le 2n$.
3. At $i=j=n$, the unique outward path gives $|(A^n e_0)_n|=2^{n(n+3)/2}$. Its square is at least $2^{n^2}$, which eventually exceeds the squared upper bound $(D n^4)^n$ for any fixed $D$.

Consequently the terms are unbounded for every nonzero $z$ (*no_taylor_bound*, *zero_radius*, *no_analytic_extension*). This is a failure of analyticity at the pulse. The measured value and the weighted perturbation energy both remain bounded. In this example truncation **removes** the singularity in analyticity. It gives no general rule that projection creates a singularity.

## From derivatives to readings

The [impedance work](../lean/mathlib/Unification/WholeImpedance.lean) also asks what a single point of contact can reveal. Here the observable is a scalar pulse, and the question is whether its time shifts span finitely many independent traces.

For each $n$, the moment matrix $(m_{i+j})_{0\le i,j<n}$ is invertible by *hankel_kernel* in the earlier module. Every outward and return link is nonzero. To replace derivatives by actual readings, use a finite-dimensional observation.

- Let a smooth vector curve take values in $\mathbb R^n$. The span of its values strictly inside $(0,T)$ is closed. By continuity it contains the endpoint value. It contains the derivatives by taking limits of difference quotients. Repeat for all orders. If the first $n$ derivatives starting with order zero at the endpoint span the space, some $n$ interior values already span it (*interior_samples*).
- Apply this result to the vector $(y,y',\ldots,y^{(n-1)})$ to choose the first set of delays. Transpose the resulting invertible matrix and apply the same argument to the vector $(y(\,\cdot+t_j))_j$. This leaves only ordinary values $y(s_i+t_j)$ (*sample_rank*).
- Invertibility is open. A positive error margin exists for the chosen finite matrix (*robust_samples*). If a prediction has the form $Z_{ij}=v_j(u_i)$ with $u_i$ in a $d$-dimensional vector space and the $v_j$ linear, its rank is at most $d$. Entrywise errors below that margin therefore force $d\ge n$ (*sample_dimension*).

For a time-independent linear evolution $P$, take $u_i=P(s_i)e_0$ and $v_j=cP(t_j)$ for a linear probe $c$. The argument needs only the factorization. It does not exclude a nonlinear clock programmed to replay a single trace. At a fixed detector this is one trace. The model assumes an infinite chain and does not derive the spatial dimension or demonstrate an infinite cascade in a physical fluid.

For example, take $n=5$. At most 25 scalar readings suffice, at a precision specific to that design, to exclude every four-state linear realization of this response. That test counts independent state variables. Spacetime coordinates label where and when a reading was made. They play a different role in the measurement.

The two approximation statements have different quantifiers. At any fixed positive accuracy on a bounded interval, some finite cut suffices. For any fixed number of linear state coordinates there is an experiment precise enough to rule it out. Lean gives existence of the delays and tolerance. It does not give a practical lower bound on the tolerance as $n$ grows.

## What survives a measurement floor?

Rust evaluates finite matrix exponentials by scaling and squaring in $w_j=2^{-j}x_j$ coordinates, where the off-diagonal part is skew-symmetric. It counts singular values above $m\varepsilon$ for an $m\times m$ sample matrix. Entry errors at most $\varepsilon$ change the matrix by at most $m\varepsilon$ in Frobenius norm and hence in operator norm. This is a conservative test. A direction below the threshold may still be measurable by another design.

The fixed 12-shell cut gives the following counts. The initial 31 readings include time zero. The positive quadratic delays are $1.875(i/16)^2$ for $1\le i\le16$ on both axes. Counts of readings refer to distinct requested times.

| Design | Readings | Last time | $\varepsilon=10^{-3}$ | $10^{-6}$ | $10^{-9}$ |
|---|---:|---:|---:|---:|---:|
| Uniform, step $1/512$ | 31 | 0.05859 | 1 | 2 | 3 |
| Uniform, step $1/64$ | 31 | 0.46875 | 2 | 3 | 4 |
| Uniform, step $1/8$ | 31 | 3.75 | 2 | 4 | 4 |
| Uniform, step $1/32$ | 121 | 3.75 | 2 | 4 | 5 |
| Quadratic delays | 122 | 3.75 | 2 | 4 | 5 |
| Uniform, step $1$ | 31 | 30 | 1 | 2 | 3 |
| Control $e^{-2t}$, step $1/8$ | 31 | 3.75 | 1 | 1 | 1 |

At the finest error floor, both denser designs recover a fifth direction. There is no demonstrated advantage to quadratic spacing at comparable cost. The control follows from the zero return derivative at $\beta=-1$. The experiment is floating point. It demonstrates finite-cut resolution and gives no certified singular values for the infinite response. For example, at $N=12$ and $t\le3.75$ the rigorous cutoff bound is about 0.061, much larger than the tested floors.

## Reproduce

```sh
(cd lean/mathlib && lake build Unification.CascadeTime)
cargo test --locked --release --manifest-path rust/Cargo.toml --example cascade_time
cargo run --locked --release --manifest-path rust/Cargo.toml --example cascade_time
```
