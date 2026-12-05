# What a physical derivation still has to explain

The forward count already identifies zero multiplicities by winding. To address their location, use the record to undo one unit of input. This gives a causal signal whose stability would force the line. It also gives a way to distinguish stability from phase averaging. [Forward record](FORWARD_RECORD_WEIGHTS.md)

## Undoing one input using previous writes

Let d(n) be the number of states added at rank n, with d(1)=1. A path of rank a followed by a path of rank b writes at rank ab. To reproduce just the first input, solve the triangular system

$$
\sum_{ab=n}d(a)h(b)=\mathbf{1}_{n=1}.
$$

All coefficients h(n) are determined by earlier ones. The ordinary record has d(n)=1, giving h(n)=μ(n) by inclusion–exclusion. In a single prime mode the inverse subtracts one copy delayed by log p. Combining distinct primes gives one minus sign per prime and cancels labels containing a prime square. This identifies a linear signal reconstruction procedure. Erasing microscopic states would require a specified device and a work budget.

Let M(x)=Σₙ≤ₓ h(n). After a unit step input, the output at log rank u is M(exp u). A receiver with amplitude damping σ registers the dimensionless integrated squared response through rank N,

$$
E_\sigma(N)=\int_0^{\log N} e^{-2\sigma u}|M(e^u)|^2\,du.
$$

A hardware implementation would have to identify which observable carries this amplitude, how its calibration sets the energy per squared unit, and what keeps the total supplied energy bounded as N increases.

For ordinary zeta, a uniform bound on E for each σ>1/2 would suffice. By Cauchy–Schwarz, the Laplace transform of M(exp u) would then converge locally uniformly throughout Re s>1/2, using σ strictly between 1/2 and Re s. For Re s>1 the transform is 1/[sζ(s)] by integrating the step response term by term. Continuation therefore forbids any zeta zero to the right of the line. Reflection forbids a zero to the left within the critical strip. Conversely, the usual consequence of RH that M(x)=O(x^(1/2+ε)) for each ε>0 makes all these integrals finite. Thus the mathematical bound has the strength of RH. To explain it physically one needs an energy or cancellation law obtained independently from the detector. No bound at σ=1/2 is required. [Möbius sum bound under RH](https://arxiv.org/abs/1108.1524)

## What phase averaging actually buys

For a finite set of primes P and s=σ+it the inverse response of the separate prime filters is B(s)=∏ₚ∈P(1−p⁻ˢ). Distinct products give distinct log frequencies. Consequently the infinite-time average of |B|² is exactly ∏ₚ(1+p⁻²σ). This stays bounded as P increases for σ>1/2. The supremum of the amplitude over t is ∏ₚ(1+p⁻σ), since rational independence of the prime logarithms allows their phases to approach −1 simultaneously. That supremum diverges for σ≤1 as P exhausts the primes. With σ=5/8 and primes through 997, the root-mean-square amplitude is about 1.79 and the supremum amplitude exceeds 1,031. Supremum need not mean an attained alignment or a practical recurrence time. [Prime phase recurrence](../lean/mathlib/Unification/PrimePhaseCycles.lean)

There is a further obstruction to an energy proof based on adding a prime to every future rank at once. For fixed 1/2<σ<1, let Mₚ be the inverse step response using all primes ≤P and all products of those primes. Suppose that the full-horizon Eσ for this sequence had a bounded subsequence with P tending to infinity. In weighted L² take a weakly convergent subsubsequence. On every finite log-rank interval its step response eventually agrees exactly with M, so the weak limit is the damped M. Pairing it against exp(−(s−σ)u), for real s>σ, would give the pointwise limits of ∏ₚ≤P(1−p⁻ˢ)/s. That limit vanishes on σ<s<1 because Σₚ 1/p diverges. For s>1 it equals 1/[sζ(s)] and is positive. The Laplace transform of the weak limit is analytic on Re s>σ, which contradicts these two limits. A bound based on this ordering therefore fails even in the ordinary gas. The causal instrument first fixes the finite total-rank horizon N.

## Where interference enters the physical budget

The finite observable can be evaluated as the sum of |M(n)|² on each log-rank bin, weighted by [n⁻²σ−(n+1)⁻²σ]/(2σ). Equivalently its Gram matrix through N has entries [max(m,n)⁻²σ−N⁻²σ]/(2σ). Positivity of this matrix holds for every input. Boundedness as the horizon increases requires control of the coherent sum.

When the new inverse impulse h(n) arrives, the change in |M(n)|² is |h(n)|²+2 Re(h(n)·conj M(n−1)). At rank 5 in the ordinary clock, M(4)=−1 and μ(5)=−1. The squared amplitude rises from 1 to 4. Counting only the new impulse's squared amplitude would allocate 1 to an increase of 3. Earlier destructive interference can matter to a physical energy account. An example of a sufficient physical mechanism would be an independently defined nonnegative storage V of the reader and its source. If, after the initial preparation, the decrease V(n)−V(n+1) pays for the bin's squared readout at every rank, then the accumulated response is bounded by V(1). A finite total external work allowance can be included as well. Defining V to be the unknown future tail of E would presuppose the desired result. No storage with the required calibration has been derived here.

## A failure mode in the control

For the 27-state readout the sector polynomial in q=16⁻ˢ is (1+2q)(1+8q). Its inverse coefficient at qʲ is (−1)ʲ(8ʲ⁺¹−2ʲ⁺¹)/6. In the full inverse record the same number occurs at rank 16ʲ because μ of every positive power of 16 is zero. Thus the squared per-rank inverse signal already diverges when summed with weight n⁻²σ for σ≤3/4. For the coherent integral, a zero on the 3/4 row also precludes a uniform Eσ bound for σ<3/4 by the Laplace argument. In the bare gas the diagonal sum Σ μ(n)² n⁻²σ converges for every σ>1/2. It removes only the diagonal part of the problem.

| Rank cutoff | Ordinary E at σ=5/8 | 27-state E at σ=5/8 |
|---|---:|---:|
| 256 | 0.9577435 | 3.8314193 |
| 4,096 | 0.9756189 | 10.4382934 |
| 65,536 | 0.9827579 | 23.9900411 |
| 1,048,576 | 0.9861855 | 51.3816578 |

The integer deconvolution is exact through the displayed horizon. The integrals are floating-point evaluations of exact finite sums. The ordinary finite trend alone gives no infinite-horizon bound. [Reproducible checker](../check/verify_inverse_clock_response.py)

There is an independent frequency-response test. If the completed logarithmic derivative ξ′/ξ is physically realized as a passive driving-point response in z=s−1/2 with the usual input/output work pairing, its real part must be nonnegative on Re z>0. Lagarias proved the strict positive-real inequality there is equivalent to RH for ordinary ξ. At s=0.70+iπ/log 16 the real part evaluated from the count, with standard gamma and pole completion, is approximately +0.009299 for ordinary zeta and −17.519439 for the centered 27-state completion. The prior off-line control gives a negative witness even without a zero input table. For the control the extra term at this frequency is exactly −2L sinh(0.20L)/(5/2−2 cosh(0.20L)), where L=log 16. A negative calculated response excludes the proposed passive interpretation of that control observable. It does not imply energy extraction from a clock. An independently identified power supply, output and storage would be needed to interpret either sign physically. [Lagarias’s positivity theorem](https://websites.umich.edu/~lagarias/doc/positivity.pdf) · [Willems on supply and storage](https://doi.org/10.1007/BF00276494)
