# A scale coordinate from resolved frequency records

A clock that identifies every distinct frequency of the prime gas can use the number of frequency lines between two readings as a signed length. Multiplying both clock labels by n gives exactly n times this length. Comparing those lengths against increasingly fine reference units recovers the signed integer lattice and its real completion. Recording the number of microscopic states instead changes the finite-scale action. A one-sided count test then detects the 27-state obstruction. The squared norm supplied by the shared coordinate fails a separate test against the ordinary Weil form.

## Measuring a length without postulating positions

Assume a prime gas with independently countable occupations, angular frequency log p for each prime p, and a detector that resolves every distinct frequency. A record lists a finite occupation count νₚ for each excited prime. Combining two records adds their counts component by component. Their energies add as well. For one record the frequency is Σₚ νₚ log p = log m, where m = ∏ₚ p^νₚ. Unique factorization gives one such line for each positive integer. Adding a fixed occupation record with label n therefore takes the line log m to log(nm). This derives multiplication of labels inside the prime-gas model. The choice of elementary frequencies log p is an input. [Prime occupation model](../lean/mathlib/Unification/Primes.lean)

Order the observed frequencies. At the line log m the number of distinct lines at or below it is m. This is an ordering of the frequency readout, independent of the order in which a trajectory visits states. For two readings define Δ(a,b) as the second rank minus the first. Direct counting gives

$$
\Delta(a,b)=b-a,\quad \Delta(a,b)+\Delta(b,c)=\Delta(a,c),\quad
\Delta(na,nb)=n\Delta(a,b).
$$

Every integer occurs as such a difference of positive ranks. Equal endpoints supply zero and reversing endpoints supplies the negative integers. The elementary rank interval fixes a unit. Ratios of positive calibration lengths give the positive rationals, dense in the positive reals. With a reference of N intervals, a length k has numerical value k/N. These increasingly fine grids give a real coordinate in the limit and the same rule x ↦ nx. Counting each line once gives its normalized distribution on the unit interval as ⌊Nx⌋/N, within 1/N of x. Thus uniform counting in this readout has Lebesgue measure dx as its continuum limit. It is possible to infer this from a full-support record even when its individual return amplitudes are unequal. Direct thermal sampling gives different weights. [Rank and calibration theorems](../lean/mathlib/Unification/ClockRecordScale.lean)

There is a second operational check. The beat between m and n has logarithmic gap log(m/n). Any continuous calibration of these gaps that agrees with all measured ratios m/n extends uniquely to exp on the real gaps. With the Fourier convention ∫w(t)exp(itu)dt, multiplying the time window by exp(−it log n) translates its frequency transform by +log n. Writing x = exp(u) for frequency coordinate u, this translates a feature centered at x to nx. In the rank-space measure dx the norm-preserving realization is f(x) ↦ n⁻¹ᐟ²f(x/n). Reading in log coordinates u uses du = dx/x, with the usual square-root change of density. The frequency window and the additive Fourier transform of a spatial scale probe in the earlier Gaussian construction are different measurements. [Gaussian scale model](SCALE_MODE_TRACE.md)

The rank test distinguishes two readouts on the same gas. Each of the 27-state intervals 6→7 and 7→8 initially contains one new microscopic state. Doubling the endpoints gives 12→14 and 14→16. Their respective microscopic counts are now 2 and 12. No function of the original microscopic interval length can give both answers under doubling. Counting distinct frequencies gives 2 in both cases. Coarse normalized cumulative counts converge to the same continuum because the microscopic count through m is m + 10⌊m/16⌋ + 16⌊m/256⌋ = (27/16)m plus a bounded error. The continuum limit alone loses the distinction.

Critical equilibrium supplies a probability calibration too. The range of the original Bost–Connes isometry μₙ has probability 1/n at β=1, including in the product when the detector is μₙμₙ* ⊗ I. One must specify which event is recorded. For divisibility of the *total* label, including the spectator, the probability is

$$
P(n)=\frac{16+10\gcd(n,16)+\gcd(n,256)}{27n}.
$$

In particular P(2)=19/27 and P(16)=4/9, which differs from P(2)⁴. Even in the bare gas the divisibility events for 2 and 3 intersect with probability 1/6. Replacing them with nested threshold intervals of lengths 1/2 and 1/3 would give 1/3. The scalar coordinate describes the frequency ordering and label action. The event algebra retains additional information. [Cylinder probabilities](../lean/mathlib/Unification/ClockCylinderScale.lean) · [Bost and Connes](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/CONNES/1994-1998/M_95_38/M_95_38_web.pdf)

## Testing the squared norm on the derived coordinate

The additive rank intervals justify an integer lattice, and counting gives a Hilbert norm. These facts allow the previously specified Gaussian and lattice coupling. They do not themselves select a physical probe, its Fourier dual, or the measure that counts zeta zeros. To test the ordinary norm directly use the same pulse in the log coordinate, transported into L²(dx) by the unitary map f(u) ↦ x⁻¹ᐟ²f(log x).

Let h be the unit-height triangular pulse of half-width 1/5 and fᴰ(u)=h(u)−h(u−D). With either delay below the pulses are disjoint. Their squared L² norms are both exactly 4/15. The complete ordinary Weil values differ, even up to a common choice of units. The intervals below include the tails of the scale-mode series and are cross-checked against an independent zero sum with its own tail bound.

| Delay D | Squared coordinate norm | Full ordinary Weil interval |
|---|---:|---:|
| log 3 | 4/15 | (0.08535, 0.08537) |
| log 4 | 4/15 | (0.02043, 0.02045) |

For the control a separate pulse with D=log 256 has full Weil value below −1.571. This rules out a positive squared-norm representation of its full form on all probes. For ordinary zeta an abstract norm follows from the zero-location theorem as Σγ |F(γ)|². The clock derivation yields the coordinate but does not produce that sampling measure. [Interval checker](../check/verify_record_scale_action.py) · [Previous independent control test](SCALE_MODE_TRACE.md#test-on-the-prime-side-and-independently-on-the-zeros) · [Weil positivity](https://arxiv.org/abs/2006.13771) · [Verified RH work](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)

One way to specify the missing physics is by its observable. For a scale probe f, the clock would need to produce a linear output Rf from its dynamics such that ⟨Rf,Rh⟩ equals the polarized full Weil form for every admissible pair f,h. On ordinary zeta this means deriving the spectral weight that counts each zero ordinate with its multiplicity. The two delays above already test a proposed observable’s response to changing the separation between pulses. Merely integrating |f|² against the scale measure discards that information when their supports are disjoint.

## A positive test made from the same rank counts

For the following test, use the reciprocal coordinate x = 1/y, where y is the positive rank cutoff in units of the first line. An increase of the cutoff y by a factor n sends x to x/n. The count at that cutoff is C(1/x). Subtract it from the continuum reference R/x, where C(y)=⌊y⌋, R=1 for the bare gas and C(y)=Σᵣ aᵣ⌊y/r⌋, R=Σᵣ aᵣ/r for the control. Here (r,aᵣ)=(1,1),(16,10),(256,16). The residual b(x)=R/x−C(1/x) is the ordinary fractional part {1/x} in the bare gas. In the control it is b₀(x)+10b₀(16x)+16b₀(256x), with b₀(x)={1/x}.

Comparing the counts at resolutions k and 1 cancels the continuum term. Write φₖ(x)=b(kx)−b(x)/k. This record vanishes for x>1. For the bare gas it has value (m mod k)/k on the bin 1/(m+1)<x≤1/m, of length 1/[m(m+1)]. This gives an elementary test of how closely linear combinations of forward count records can reconstruct the unit window χ = 1 on (0,1] and zero elsewhere.

| Reconstruction of χ | Squared L² error |
|---|---:|
| Bare gas using just φ₂ + (3/2)φ₃ | (0.09832, 0.09931) |
| 27-state model using any number of forward count records | ≥ 5/9 |

The first interval comes from exact rational sums on 1,024 bins and the entire remaining tail. For ordinary zeta the statement that the infimum of this error over all finite linear combinations is zero is the integer-dilation Nyman–Beurling criterion. To see why canceling the tail preserves the criterion, an approximant Σcₖb₀(kx) has tail (Σcₖ/k)/x on x>1. Approximation to χ forces Σcₖ/k → 0, so subtracting (Σcₖ/k)b₀(x) preserves convergence and gives a combination of the φₖ. The finite test does not establish this limiting statement. A distance-to-a-span criterion and the Weil functional evaluated on a probe are different quantities. [Báez-Duarte’s strengthening](https://arxiv.org/abs/math/0205003)

### Why the control fails

Extend inputs by zero above x=1 and write C f(x) = f(x)+10f(16x)+16f(256x) for the control synthesis operator. Every dressed count record equals C applied to its bare counterpart. Define g(x) = (−2)ʲ on the bands 16⁻⁽ʲ⁺¹⁾<x≤16⁻ʲ, j≥0. Changing variables gives ⟨g,f(16x)⟩=−⟨g,f⟩/8 for every input. Therefore the complete dressed output has zero overlap with g, since 1−10/8+16/64=0. The target window has overlap 5/6 with g and the squared norm of g is 5/4. Orthogonality and Cauchy–Schwarz give

$$
\|\chi-Cf\|^2\ \ge\ \frac{(5/6)^2}{5/4}=\frac59.
$$

The same bound holds on the closed span of dressed count records. It is sharp for unrestricted causal inputs f. On band j, take f equal to the coefficient of zʲ in 1/[3(1−z)(1+2z)²]. These coefficients are O((j+1)2ʲ), square-integrable against band lengths (15/16)16⁻ʲ. Multiplying their generating function by 1+10z+16z² gives 1/(1−z)−(2/3)/(1+2z), so the residual is exactly (2/3)g. Sharpness here concerns all supported inputs. The lower bound for the count-generated subspace needs no density assumption. [One-sided Hilbert-space bounds](../lean/mathlib/Unification/ThetaRecordQuotient.lean) · [Exact arithmetic checks](../check/verify_record_scale_action.py)

The missing direction identifies the same interior root that produces the control’s off-line zeros. In the half-line coordinate u = −log x, norm-preserving forward dilation by 16 is a unilateral delay S. The control acts as (I+S/2)(I+2S). Its interior root z=−1/2 gives a decaying alternating mode in the adjoint kernel. Substituting z=exp[−(s−1/2)log16] locates that row at Re s=3/4. Reflection gives the row at 1/4. This is a mode of the recording operator and its boundary condition, distinct from a microscopic energy of the gas.

With both delay directions available, the centered multiplier is 5/2+2 cos(t log16), everywhere between 1/2 and 9/2. It has a bounded inverse, so the closed span of all two-sided translates is identical before and after dressing. A quotient depending only on that span cannot distinguish the two Weil forms. Keeping a forward boundary exposes the missing direction. The boundary means x≤1 with zero extension, or u≥0. It specifies what a record retains. Irreversibility of microscopic time is a separate physical hypothesis. [Two-sided span theorem](../lean/mathlib/Unification/ThetaRecordQuotient.lean) · [Finite filter checks](../check/verify_theta_orbit_filter.py)

The next calculation derives the forward boundary from the first occupied rank, then reads zero multiplicity from the phase of a damped copy of that count. [Forward boundary and zero weights](FORWARD_RECORD_WEIGHTS.md)

Run both checks from the authoring checkout. The same-probe comparison uses mpmath and the previously archived zero table.

```sh
python3 -B checks/verify_record_scale_action.py
python3 -B checks/verify_theta_orbit_filter.py
```
