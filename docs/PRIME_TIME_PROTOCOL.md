# Physical-time prime-clock test

## Prediction and scope

The candidate prediction is that the two strongest resolved oscillations in a fixed vorticity sensor have angular-frequency ratio log(3)/log(2) ≈ 1.58496, and that this ratio survives doubling the transverse weight of the Laplacian. The spatial zeta trace supplies no absolute temporal frequency. We test the ratio without fitting a time scale. This is a proposed dynamical hypothesis for the specified states. We will report each geometry even if the spectra disagree or the two lines are unresolved.

## States and recording

- Use the finite Euler–Zeitlin equation on a seven by seven torus. Write the Fourier matrices as T(a,b) = DᵃSᵇ, with Dⱼⱼ = exp(2πij/7) and S eⱼ = eⱼ₊₁. Start both runs from W = X − X*, with X = T(1,0) + T(2,1). The stream-function symbol is 1/(a² + c b²) away from zero. Use c = 1 for the square and c = 2 for the rectangular comparison, in the same coordinates.
- Record real vorticity at the one fixed point (π/5, π/7). In signed indices −3 through 3, use the symmetric Weyl matrices J(a,b) = exp(−πiab/7)T(a,b). Reconstruct the point signal as the real part of the sum of −i Tr(J(a,b)* W) exp(i(ax+by))/7. Keep the input amplitudes and sensor coordinates fixed.
- Sample physical time at spacing 1/8 for 8192 samples from t = 0. Analyze [0,512) and [512,1024) separately. Repeat each run with fourth-order Runge–Kutta step 1/32 and 1/64. In every run require maximum relative drift in the quadratic energy and enstrophy below 0.00003 over recorded samples.

## Decision before seeing the data

1. For each half, remove the sample mean, apply the periodic Hann window and take the real FFT. One frequency bin is 2π/512 radians per time unit. Consider strict local maxima with at least eight cycles per half-window and angular frequency at most 6. Use the bin centers. Select the strongest eligible peak, then the strongest remaining peak at least four bins away and at least one tenth as high in amplitude. Break an amplitude tie with the lower frequency. Sort this pair by frequency. Every step uses the same rule for the two geometries and the controls.
2. Give each selected center a ±1-bin resolution allowance. For the ratio, divide the lower edge of the high-frequency interval by the upper edge of the low-frequency interval, and vice versa. These allowances describe spectral resolution and are not sampling confidence intervals.
3. For a given geometry, the same two peaks must recur in both halves and at both integration steps. For each of the two peaks the four allowances must share a common frequency. If a pair is missing, unstable, or either invariant fails its gate, label the result **unresolved**. If all four ratio allowances contain log(3)/log(2) and exclude 3/2, label the candidate **consistent**. If all four exclude log(3)/log(2), label it **excluded for this leading pair**. Any other case is **unresolved**. The geometry-invariance prediction requires both geometries to be consistent.
4. Use two analytic calibration signals at the same sample times. The continuous Euler solution u = (1,g(x−t)) with g(z)=sin(2z)/2+sin(3z)/3 gives the sensor cos(2(x−t))+cos(3(x−t)). The detector must find 3/2 and exclude the prime-log ratio in both halves. With two injected tones of angular frequency 2 and 2 log(3)/log(2), it must select the prime-log ratio and exclude 3/2. No simulated trajectory is used to choose these controls or this rule.

Slow variations below the eight-cycle cutoff and lines weaker than the amplitude threshold lie outside this test. An isolated match in a broad spectrum does not identify a physical generator.

## Numerical sensitivity after the frozen runs

The original comparison was unresolved in both geometries. At step 1/32, the relative enstrophy drift exceeded the frozen gate in each run. In this separate diagnostic, retain the original step-1/64 output and collect one new step-1/128 trajectory per geometry. Use the same detector, samplings, time windows, invariant threshold and decision rule. Report both verdicts alongside the original results. The original four trajectories and their decision stay in the primary record. No further step or parameter change is part of this diagnostic.
