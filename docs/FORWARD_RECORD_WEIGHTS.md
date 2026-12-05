# Zero weights from a forward count record

An instrument that counts upward from the first occupied rank produces a record with a first edge. A damped transform of that record measures the location and multiplicity of zeros, including off-line zeros in the control. Reading the zeros on the central line gives a positive quadratic form. Equality with the full ordinary Weil form then uses the zero-location theorem. The construction identifies an observable a detector could compute. It does not establish that microscopic time evolution selects that observable.

## Where the boundary comes from

Let C(y) count microscopic states of rank at most y, with the first occupied rank set to 1. The ordinary count is ⌊y⌋. The 27-state count adds 10⌊y/16⌋ + 16⌊y/256⌋. Compare two resolutions on the same record, using u = log y and an integer k ≥ 2,

$$
r_k(u)=C(e^u)/k-C(e^u/k).
$$

In both systems the count is zero below rank 1 and one from rank 1 up to rank 2. Consequently r is zero before u = 0 and is 1/k throughout the interval 0 ≤ u < log 2. Translating the record to r(u−h) preserves its zero prehistory exactly when h ≥ 0. Every advance leaks signal on an open interval before the origin. An instrument that instead stores signed beat differences has data on both sides. The direction here is increasing resolution of the count. The derivation assumes access to the count through each cutoff and single occupancy of the first rank. [First-rank and delay theorems](../lean/mathlib/Unification/ClockRecordOrigin.lean)

## What the detector measures

Set k = 2. For ordinary zeta the value following rank n is 1/2 on odd n and zero on even n. With positive damping σ and Fourier frequency t the response is

$$
\Phi(s)=\int_0^\infty r_2(u)e^{-su}\,du,\qquad s=\sigma+it.
$$

Each jump of the ordinary record has size (−1)ⁿ⁻¹/2 at u = log n. Integration by parts gives 2sΦ(s) = Σ (−1)ⁿ⁻¹ n⁻ˢ, the Dirichlet eta function. More generally, if Z(s) is the Dirichlet series with coefficients equal to the microscopic count increments, the transform for any k ≥ 2 satisfies

$$
\Phi_k(s)=\frac{k^{-1}-k^{-s}}s Z(s).
$$

This follows first by integrating the two cumulative counts separately for Re s > 1. Their comparison is bounded for both gases, so its Laplace integral is analytic on the larger half-plane Re s > 0. In the 27-state model the signal is the ordinary signal plus ten copies delayed by log 16 and sixteen copies delayed by log 256. Thus Z(s) = ζ(s)A(s), where A(s) = 1 + 10·16⁻ˢ + 16·256⁻ˢ. Throughout the open strip the detector factor is analytic and nonzero since |k⁻ˢ| > 1/k. Zeros retain their precise multiplicities. On the strip boundary the numerator can vanish, including at s=1 where it cancels the ordinary pole. Counting zeros of the detector on that boundary would give a different observable. [Transfer and order theorems](../lean/mathlib/Unification/ClockRecordTransfer.lean) · [Dirichlet eta identity](https://dlmf.nist.gov/25.2#E3)

Scan the complex response in the two real settings σ and t. A counterclockwise circuit around an isolated zero counts phase turns. If Φ(s) = (s−ρ)ᵐa(s), with a analytic and nonzero nearby, the winding is m. Equivalently the distributional Laplacian Δ log|Φ| divided by 2π gives a positive point mass m at each zero in the strip. The latter measurement uses amplitudes over a two-dimensional region. Power at a single damping produces a different measurement because the signal vanishes at the very points whose weights are sought. Unknown overall gain and analytic nonvanishing filters leave the local winding unchanged.

A readout concentrated on the central line can also use a narrow damping scan. Write L(σ,t) = log|Φ(σ+it)|. In distributions against compactly supported smooth functions of t,

$$
\frac{\partial_\sigma L(1/2+\epsilon,t)-\partial_\sigma L(1/2-\epsilon,t)}{2\pi}\,dt
\ \longrightarrow\ \sum_{\Re\rho=1/2}m_\rho\,\delta_{\Im\rho}.
$$

Indeed each central zero contributes its multiplicity times ε/[π((t−Im ρ)²+ε²)]. Locally the other terms tend to zero. The same conclusion follows from contours shrinking to the line. Integrating |f̂(t)|² against this measure gives a squared norm of the sampled record (a seminorm on probes). For the full form an off-line zero instead contributes the analytic continuation f̂(z) times the conjugate of f̂ at its conjugate argument, with z=(ρ−1/2)/i. A positive planar mass can therefore give a negative contribution to the full form. For ordinary zeta the verified location of all zeros identifies the central-line readout with the full form for every admissible probe. The causal transform supplies the multiplicities without fitting them. Establishing central-line support from a physical principle remains a separate question. [Independent Lean verification](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) · [Suzuki on Hilbert spaces for the Weil distribution](https://arxiv.org/abs/2301.00421)

## Two pulse delays and a control that can change the sign

Use the unit-height triangular pulse h with half-width 1/5 and f(u) = h(u)−h(u−D). Moving both pulses equally to put them after the first rank preserves the autocorrelation and every value below. For a zero with z=(ρ−1/2)/i the analytic test is H(z) = (1/5)² sinc(z/10)⁴(2−2 cos Dz), with sinc v = sin(v)/v.

| Delay D | Ordinary full | 27-state central-line readout | 27-state full |
|---|---:|---:|---:|
| log 3 | ≈0.08536 | ≈0.08536 | ≈1.56408 |
| log 4 | ≈0.02045 | ≈0.02045 | ≈1.49916 |
| log 256 | ≈0.08593 | ≈0.08593 | ≈−1.57762 |

The full predictor computes Z′/Z from the count increments using Euler–Maclaurin summation on all four sides of a rectangle. The residue at the raw count’s pole at 1 is restored after integration. The predictor takes no zero ordinates, prime weights or gamma evaluator as input. A separate finite-height check used 3/8 < Re s < 5/8 through height 256.25. This band excludes the extra control rows and agrees between models within 2.0×10⁻¹² on all three pulses. It includes any possible ordinary zeros throughout its width. A second evaluation uses the earlier prime, gamma and pole interval calculation as a check. Finite contour quadrature uses floating point with grid, height and summation-order checks. The exterior sum admits a separate analytic bound. [Pulse checker](../check/verify_forward_record_pulses.py) · [Explicit zero-count bound](https://arxiv.org/abs/2107.06506) · [Independent interval method](SCALE_MODE_TRACE.md)

The checker also evaluated the two-damping log-amplitude measurement directly, retaining the detector factor in Φ₂ and truncating the frequency integral at height 64.25. For ε = 0.04, 0.02 and 0.01 the maximum differences from the same-height central contour were 0.00764, 0.00405 and 0.00209 for the ordinary gas, and 0.0750, 0.0370 and 0.0184 for the control. Across all six cases every halving reduced the difference by a factor between 0.494 and 0.530. The relatively large finite-damping error in the control matters when interpreting an experimental reading. These figures test the smoothing limit over the three stated settings.

The control correction at both short delays is exactly (8/15) log 16 in the full form. The pulse autocorrelations at the positive lags j log 16 vanish there. At log 256 the total correction is −(3/5) log 16. In contrast, the central measure is exactly unchanged because the two roots of A(s) = (1+2·16⁻ˢ)(1+8·16⁻ˢ) have real parts 1/4 and 3/4, repeated at imaginary parts (2j+1)π/log 16. Projecting those rows onto their imaginary ordinates would also fail. At D = log 256 the projected zeros would all contribute zero because cos(D Im ρ)=1, whereas the continued autocorrelation at the actual zeros is negative.

An independent search proposed disks directly from the transform. Interval Euler–Maclaurin bounds and Rouché’s theorem certify exactly one zero counted with multiplicity in each radius-10⁻⁶ disk centered at 0.5000000000+14.1347251417i (ordinary) and 0.2500000000+1.1330900355i, 0.7500000000+1.1330900355i (control). The search makes no completeness claim outside those disks. A separate finite integral of the raw step waveform checks the transform against its explicit omitted-signal bound. [Local winding certificates](../check/verify_record_winding.py)

## What finite observation can establish

With the signal observed through u=U and bounded in magnitude by B, the omitted damped transform is at most B exp(−σU)/σ. Away from zeros this can certify a winding if the error stays below the modulus on its entire contour. Near a zero the phase is sensitive to the discarded tail and to readout noise. A mathematical transform specified by an exact infinite count law supplies more information than any finite experiment.

There is an exact family exhibiting this limit. For an integer b≥2 set M=b⁴, and add sectors with multiplicities b+b³ at scale M and M at scale M². The early count through any rank below M agrees with the ordinary model. Its new factor (1+b M⁻ˢ)(1+b³ M⁻ˢ) has off-line rows at 1/4 and 3/4 for every b. The centered factor M^(s−1/2)A(s) is invariant under s ↦ 1−s, and b=2 gives the 27-state system. Choosing b large enough places the first additional event beyond any prescribed observation window. Identical record prefixes and exact reflection can coexist with different full zero measures.

Run the two checks from the source checkout with Python 3, mpmath, NumPy and SciPy.

```sh
python3 -B checks/verify_record_winding.py
python3 -B checks/verify_forward_record_pulses.py
```
