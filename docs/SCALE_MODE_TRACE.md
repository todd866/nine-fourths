# Which modes give the gamma-factor growth?

The prime clock by itself resolves the energies log n. An even real coordinate on which the clock acts by dilation gives a second, explicitly countable set of modes. They are the value and successive even spatial derivatives of the scale probe. Their trace gives the frequency-dependent part of the real gamma term. Combining this with the Fourier normalization, the integer-lattice pole terms and the prime weights inferred from the model’s sector counts reproduces the complete ordinary and 27-state Weil forms. The extra coordinate and its Fourier duality are inputs to this model.

## What refinement resolves

At angular frequency cutoff T ≥ 0 the bare clock has ⌊exp(T)⌋ energy levels including its stationary level. The 27-state control has just as many distinct frequencies. Its microscopic count is N + 10⌊N/16⌋ + 16⌊N/256⌋ with N = ⌊exp(T)⌋. Both counts grow exponentially. A fixed change of time units preserves exponential growth. The number of zeta ordinates between 0 and T instead has leading term (T/2π) log T. Allowing all pairs of gas levels gives differences log(n/m), including positive gaps arbitrarily close to zero. Recovering a zero spectrum from such differences would require an additional rule selecting and weighting transitions. [Lean counting results](../lean/mathlib/Unification/ClockTraceCounting.lean) · [Counting zeta zeros](https://arxiv.org/abs/2107.06506)

On a real coordinate x take the norm-preserving dilation Dᵤφ(x) = exp(−u/2)φ(exp(−u)x). The half power follows from change of measure in L²(dx). For an even probe smooth near x = 0, its Taylor coefficient of order 2j scales by exp(−rⱼu) with rⱼ = 2j+1/2. In the quotient that keeps the first M even derivatives, dilation is diagonal. For u > 0 its trace tends to

$$
K(u)=\sum_{j\ge0}e^{-r_j u}=\frac{e^{-u/2}}{1-e^{-2u}}.
$$

These are decay rates under a change of scale. The finite traces act on Taylor coefficients at the origin. The underlying unitary operator on the whole L² space does not have this ordinary trace. An odd probe instead starts at order one and gives rates 2j+3/2. The heat semigroup of the even, dimensionless harmonic oscillator has the same trace, by retaining oscillator indices 0,2,4,… . The jet calculation obtains it directly from dilation without positing an oscillator Hamiltonian. [Lean dilation and jet traces](../lean/mathlib/Unification/ClockScaleJets.lean)

## From a mode count to an observable weight

Write g for the autocorrelation of a time probe f. For general complex f take Re g in the even real-place term. In the Fourier convention F(t) = ∫f(u) exp(itu) du, the turn-on weight of scale mode j at frequency t is

$$
w_j(t)=\frac{2}{r_j}\frac{t^2}{r_j^2+t^2}.
$$

The crossover occurs at |t| = rⱼ. A pulse of width δ probes a frequency range of order 1/δ, with a smooth response beyond that range. About 1/(2δ) rates lie below the crossover. Their asymptotic weights are 2/rⱼ. Adding these weights gives logarithmic growth. In the code the number of rates with rⱼ ≤ T increases from 8 to 32 to 128 as T increases from 16 to 64 to 256.

The normalization can be derived independently. With the Fourier kernel exp(−2πixy) on the real line the even Gaussian exp(−πx²) is self-dual. Its half-line Mellin integral, multiplied by two, equals Γℝ(s) = π⁻ˢᐟ²Γ(s/2). Equivalently, first apply the inversion Iφ(x) = x⁻¹φ(1/x), then apply the even Fourier cosine transform C. Their composition C∘I has Mellin multiplier Γℝ(s)/Γℝ(1−s). At s = 1/2+it the derivative of its phase is

$$
B(t)=\operatorname{Re}\psi(1/4+it/2)-\log\pi
    = c_0+\sum_{j\ge0}w_j(t),\qquad
c_0=\psi(1/4)-\log\pi=-\gamma-\pi/2-3\log 2-\log\pi .
$$

The equality follows from the convergent digamma difference series. In particular B(t) approaches log(|t|/(2π)) with error O(t⁻²). Both parities give the same leading logarithm. At finite frequency the odd multiplier exceeds the even one by π/cosh(πt), by digamma reflection. The checker verifies this independently at t = 1/2 and t = 2. Its even multiplier integrated against |F(t)|² dt/(2π) is the gamma term in the usual zero-side sign convention. The Fourier normalization matters. Rescaling the Fourier kernel changes the constant in this formula while leaving the Taylor orders unchanged. [Burnol’s real-place conductor operator](https://arxiv.org/abs/math/9902080) · [Digamma series](https://dlmf.nist.gov/5.7.E6) · [Large-frequency expansion](https://dlmf.nist.gov/5.11.E2)

Equivalently the real-place contribution is

$$
W_\infty(f)=c_0\|f\|_2^2+
\sum_{j\ge0}\int_0^\infty
 e^{-r_j u}\|f(\cdot-u)-f\|_2^2\,du .
$$

Every integral here is positive or zero. The calibrated constant is negative. For f with square-integrable derivative the omitted sum after M rates is between zero and $\|f'\|_2^2[2/r_M^3 + 1/(2r_M^2)]$, where $r_M$ is the first omitted rate. This follows from ‖f(·−u)−f‖ ≤ u‖f′‖ and the integral comparison for a decreasing inverse cube. These bounds permit testing a finite trace against the full formula. For narrow normalized probes the density B(t) supplies the earlier log(1/δ)/δ growth. [Previous fixed-vector obstruction](TIME_RECORD_WEIGHTS.md#a-bound-for-every-fixed-clock-vector)

## Coupling the scale probe to the integer clock

The finite-place weights come from the previously derived Dirichlet recursion on the measured clock multiplicities. The pole terms can be traced to another piece of the construction. Sample the Fourier self-dual Gaussian on an integer lattice at scale y, including both signs and the zero site, to obtain Θ(y) = Σₙ exp(−πn²y²). Poisson summation gives Θ(y)=Θ(1/y)/y. For Re s > 1 the Mellin integral of Θ(y)−1 against yˢ dy/y is exactly Γℝ(s)ζ(s). Splitting the integral at one and transforming the small-y half produces the two simple poles from the constant site and its dual, as well as the completed reflection law. This specifies a coupling of clock label n to a spatial sample n y. The logarithmic Gibbs Hamiltonian alone does not prescribe that coupling. [Guinand–Weil formula, Lemma 2.2](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2023/files_CTF-2023/05-Carneiro-Milinovich.pdf#page=7)

The 27-state multiplicities produce a sum of Gaussian lattices. Normalizing their scales by 16 gives

$$
\Theta_{27}(y)=\Theta(y/16)+10\Theta(y)+16\Theta(16y).
$$

Inverting y exchanges the two outer lattices with exactly their Poisson weights, so Θ₂₇(y)=Θ₂₇(1/y)/y. Pairing the smallest and largest scales fixes 16 as the unique positive reference. Lean proves the reciprocal law for the actual integer Gaussian sum from Poisson summation. The Mellin integral with the 27 constant sites subtracted is 16ˢ Γℝ(s)ζ(s)A(s), where A(s)=(1+2·16⁻ˢ)(1+8·16⁻ˢ). Constant multiples of the completed function disappear from its logarithmic derivative. The factor 16ˢ contributes 2 log(16) g(0) in the two-sided explicit formula. Both poles remain simple. Their contributions depend on their orders. The underlying real scale coordinate, parity and sequence of jet rates are the same in both models. [Control multiplicities](TIME_RECORD_WEIGHTS.md#from-counts-to-prime-weights)

## Test on the prime side and independently on the zeros

Take a unit-height triangular pulse h of half-width w = 1/5 and set f(u) = h(u)−h(u−D). On the scale side the checker sums 512 even dilation modes, bounds every remaining mode, and includes the constant fixed by the Gaussian. For the complete form it adds the two pole evaluations, the prime terms computed recursively from the raw sector counts, and the centering contribution for the control. The table shows rounded values. The full scale-side intervals have width below 0.000010.

| Pulse separation D | Real-place trace and constant, both systems | Full ordinary ζ | Full 27-state control |
|---|---:|---:|---:|
| log 16 | −0.0953 | 0.0413 | 3.3684 |
| log 256 | −0.1104 | 0.0859 | −1.5776 |

An independent checker sums the first 300 conjugate pairs of certified ordinary zeros and the two explicit rows of additional control zeros. For the remaining ordinary zeros it subtracts the known pairs from the unconditional reciprocal-zero mass and bounds the rest of the probe over the whole critical strip. For the control it bounds both remaining progression tails by an inverse fourth-power sum. Each scale-side interval lies inside its corresponding zero-side enclosure. The change in the full form across the models is exactly +6w log 16 in the first row and −3w log 16 in the second. No global zero-location hypothesis enters these checks. [Dilation, lattice and full-form check](../check/verify_scale_mode_trace.py) · [Independent zero-side check](../check/verify_scale_trace_zeros.py) · [LMFDB zero data](https://www.lmfdb.org/zeros/zeta/)

Thus this coupling reproduces the signed explicit formula. A positive trace over extra clock states would have to explain the signed corrections as well. Even with the same scale trace and exact Fourier self-duality the control gives a negative full answer. A physical explanation of the ordinary positive form still requires dynamics that selects this real scale coordinate, its coupling to integer records, and a positive realization of the **combined** expression. [Connes and Consani on local traces and Weil positivity](https://arxiv.org/abs/2006.13771)

The subsequent rank-interval construction derives the dilation action from frequency records and tests its Hilbert norm on new pulses. [Record-derived coordinate and forward count test](CLOCK_RECORD_ACTION.md)

Run the following from the authoring checkout with Python and mpmath. The required rows from the certified zero dataset are included with the independent checker.

```sh
python3 -B checks/verify_scale_mode_trace.py
python3 -B checks/verify_scale_trace_zeros.py
```
