# Winding and finite clock resolution

A continuous clock can carry an exact arithmetic constraint even when the observer measures its phase to finite precision. In a sweep through one input cycle, advance the starting phase by a third of a turn and compare the two output phases. If their circular separation stays strictly below one third of a turn throughout the sweep, the number of signed output turns must be divisible by three. The output may still distinguish the two preparations.

## From a phase measurement to a divisor

Measure angle in turns and write ‖s‖ₜ for the distance from s to the nearest integer. Let H be a continuous unwrapped output phase, with H(t+1)=H(t)+W for an integer W. For every positive integer p there is a starting phase t for which

    H(t+1/p) − H(t) = W/p.

The increments over the p equal steps from 0 to 1 sum to W. Their minimum and maximum enclose W/p, and continuity gives an intermediate starting point with exactly that increment. If the wrapped displacement is everywhere less than 1/p, then W/p is within less than 1/p of an integer. This forces p to divide W. The identity readout H(t)=t attains the threshold everywhere for every p≥2 and has W=1, so the strict inequality is sharp. This argument specializes a classical chord theorem for lifts of circle maps. The finite-precision interpretation uses its contrapositive. [M. M. Dodson, New Zealand Journal of Mathematics 22 (1993), 23–29](https://studylib.net/doc/18486364/ch-o-rd-th-eorem-s--circle-m-a-ps-an-d-the-b-o-rsu-k)

A finite grid needs a bound between measurements. If H is L-Lipschitz and a uniform grid has N points per turn, the true maximum wrapped displacement is at most the grid maximum plus L/N. Each grid point is compared to its shifted partner. When both phases have measurement error bounded by e turns, add 2e. Thus a measured grid maximum D certifies p divides W as soon as D+2e+L/N<1/p. The shifted samples must be available as well. Choosing N divisible by p lets both readings come from the same grid. These bounds come from the triangle inequality and the fact that every phase lies within 1/(2N) of a grid point.

For d inputs and d outputs the integer matrix A records the net winding of each output around each input cycle. A sweep in integer direction v has row windings Av. If v is nonzero modulo a prime p and every output passes the sub-1/p test along that sweep, then Av=0 modulo p and p divides det A. Different primes can use different sweeps. For a full-rank winding matrix and a finite set S of such primes,

    (product of p in S)² ≤ |det A|² ≤ (E/d)ᵈ,     E = sum of Aᵢⱼ².

Hadamard's bound and the arithmetic–geometric mean inequality give the upper bound. E measures squared net winding in calibrated angular coordinates. For linear phase readouts it equals the sum of squared phase gradients. For a nonlinear readout the instantaneous gradients can vary across the cycle. A work or heat interpretation would require a constitutive law. The Lean development takes continuous lifts with specified per-cycle windings as input.

## Which winding does the dynamics select?

A carrier w evolves by w′=iw. A damped complex mode obeys

    u′ + (γ−iΩ)u = w+w³,     γ>0.

Its two real components are the measured quadratures. For w(0)=1 the attracting response is u=A w+B w³, with A=1/(γ+i(1−Ω)) and B=1/(γ+i(3−Ω)). A transient from any specified initial value decays in magnitude as exp(−γt). When Ω<2 the fundamental dominates. Continuously removing the weaker component leaves a nonvanishing signal with one turn. When Ω>2 the cubic term dominates and the same argument gives three turns. At Ω=2 the response crosses zero and its phase is undefined at that point. A turn counts net signed phase advance. For the example with γ=Ω=1 the output reverses direction during part of a cycle.

At γ=1 and Ω=3 the cubic response completes three turns, yet a third-turn change of input produces a detectable change in its phase. The change in the full complex output has magnitude √3 |A| at every starting phase. In the phase-only record the worst circular shift is strictly below 1/6 turn. After the pure cubic is factored out, the remaining complex factor lies in the disk of radius |A/B|=1/√5 about 1, so its argument has absolute value less than π/6. The divisor test therefore certifies three as a factor even though the shift remains visible. On a grid of 768 phases the computed maximum is 0.147286 turn and the interpolation allowance is 0.008120 turn. Those figures are floating-point estimates. The disk argument gives the separate analytic certificate. At Ω=1 a starting phase of 1/3 turn gives a wrapped displacement greater than 1/3, excluding this certificate. In this model two complex samples with calibrated phase multiplier r distinguish every initial carrier phase when A≠0 and r³≠r. Multiplying the first sample by r³ and subtracting the second cancels the entire cubic term. Phase-only and two-quadrature measurements provide different information.

A raw real input gives a second realization. Drive the same resonator with (2 cos t)³ and retain all four signed harmonics. Their coefficients are 1, 3, 3, 1 at −3, −1, 1, 3. With γ=1/4 the resonant amplitude exceeds the sum of all three other amplitudes by more than 39/4 at Ω=1 and more than 19/12 at Ω=3. This proves winding one and three at those settings. Direct time integration from rest checks both predictions with the same continuous input waveform. The exact crossover Ω=2 above applies to the equal-strength two-harmonic drive.

## Two inputs at matched total winding

Feed a real mixer the sum X of two carriers and their conjugates, with frequencies 5 and 13 and independently prepared initial phases. Ideal frequency channels read the Fourier coefficients of X+X³. The matrix below comes from the phases of those coefficients. The two configurations have the same E. Filter frequencies are specified as part of the measurement.

| Selected frequencies | Winding rows | E | Absolute determinant | Distinct outputs on the 30 × 30 phase grid |
| --- | --- | ---: | ---: | ---: |
| 5 and 39 | (1,0), (0,3) | 10 | 3 | 300 |
| 23 and 21 | (2,1), (−1,2) | 10 | 5 | 180 |
| 49 and 73 after the second mixer | (2,3), (−1,6) | 50 | 15 | 60 |

For these pure Fourier channels, a prime dividing the determinant also supplies an exact invisible translation. The second case saturates the upper bound, with |det A|=E/2=5. The computation sweeps independent preparations. The two commensurate carrier frequencies in one unperturbed trajectory traverse only a single closed loop.

Both primes can be seen in a single record. Calibrate the first pair of channels at 5 and 39 to unit amplitude, feed them into a second copy of the mixer, and select frequencies 49 and 73. Their phases are 2θ₁+3θ₂ and −θ₁+6θ₂, in terms of the original inputs. The shifts (0,1/3) and (1/5,1/5) each reproduce both outputs. They certify the lower bound 15 on the same determinant. Its measured value is 15 and its squared winding sum is 50. On the 30 × 30 grid the checker finds 60 records and 15 preparations per record.

## Relation to the arithmetic proof

In the shorter RH proof, the object bounded on both sides is a logarithmic squared covolume with an index correction. Forced divisibility at inert primes, controlled denominators and sufficiently many independent lifted forms are essential inputs. The clock construction here uses the same elementary strategy on a measured integer winding matrix. Its divisors are certified by finite phase comparisons. The oscillator frequencies, observable and coupling are ingredients of the model. Deriving the particular inert-prime gains and the chain of theta lifts would require a further identification; the oscillator examples have no such construction. [Short-proof comparison at the independently verified revision](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L82-L156)

## Verification

From the authoring checkout run

```sh
python3 checks/verify_winding_grain.py
cd ontology/formal-mathlib
lake build Unification.WindingGrain Unification.ClockAliasReadout Unification.ClockHarmonicHomotopy Unification.CubicClockSelection
```

[Continuity and resolution](../lean/mathlib/Unification/WindingResolution.lean) · [Matrix divisibility and volume](../lean/mathlib/Unification/WindingGrain.lean) · [Resonator equation](../lean/mathlib/Unification/ClockHarmonicSelection.lean) · [Nonvanishing homotopies](../lean/mathlib/Unification/ClockHarmonicHomotopy.lean) · [Two-sample recovery](../lean/mathlib/Unification/ClockAliasReadout.lean) · [Real cubic response bounds](../lean/mathlib/Unification/CubicClockSelection.lean) · [Numerical and exact checks](../check/verify_winding_grain.py)
