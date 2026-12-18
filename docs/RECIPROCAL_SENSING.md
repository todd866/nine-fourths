# What can a moving detector tell us about a fluid?

A spring can take energy from a fluid and feed it back. In this model the motion of the spring leaves a whole family of fluid states indistinguishable, even if we watch forever. Watching one adjacent Fourier amplitude as well changes the answer. With exact continuous traces, both signals together determine the entire initial shear band. With finitely many samples there are unit bands that give the same replies as zero, even if each sample time depends on the previous replies.

The common entry point is [ShearSpine](../lean/mathlib/Unification/HilbertHydrodynamics/ShearSpine.lean). The declarations below are in `HilbertSpine.ShearSector`.

## Power is exchanged in both directions

Write `q` for position, `p` for velocity and `e` for the real Fourier pair at ±(0,1,2), polarized in the first direction. The detector sees the work pairing of the fluid with this pair. The force it exerts on the fluid has the opposite sign.

```text
u' = projected fluid RHS − g p e
q' = p
p' = g ⟨u,e⟩ − ω² q − γ p
d/dt [E_fluid + (p² + ω² q²)/2] = −ν D_fluid − γ p²
```

The pairing counts both signs of the wave. The drive is twice the real part of a single signed coefficient, before multiplication by g. In a finite Fourier truncation, `coupled_exists` gives local solutions, `joint_power` proves the balance and `fluid_pays` gives strict initial transfer for the calibrated release with positive coupling and no losses.

For two packets with opposite upper signs and the same shear b, the differences in velocity divided by t² and displacement divided by t³ tend to −2gb and −2gb/3 at release (`opposite_response`). If the sign of b is unknown, reversing it together with the upper sign can preserve the whole detector record (`no_universal_sign`). The force and the readout are spatially distributed. Neither represents a point measurement.

## A limit with physical energy

Fix the carrier at ±(0,0,2) and the real coefficients xⱼ on conjugate pairs ±(0,1,2j), for integer j. Set fluid viscosity to zero. Then the shear b stays fixed and the band obeys

```text
xⱼ' = b (xⱼ₋₁ − xⱼ₊₁) − g p 1{j=1}
p'  = 2g x₁ − ω² q − γ p
q'  = p
E   = b² + ‖x‖₂² + (p² + ω² q²)/2 .
```

The shifts on this bilateral sequence space are bounded. Their difference gives a global evolution together with the oscillator (`band_exists`, `band_unique`, `band_power`). The full Fourier lattice energy and squared distance are sums of nonnegative terms (`band_total_energy`, `band_distance`).

A cube of radius 2n retains −n through n. Project the initial state and the velocity, setting missing neighbours to zero. For n ≥ 1, every one of these solutions satisfies all the finite Galerkin equations, including the equations away from the band. For each fixed initial state the sequence converges in norm uniformly over [0,T] for every finite T ≥ 0. See `galerkin_family`, `kinetic_limit` and `lattice_limit`. The last counts the error in unretained waves too. This proof uses a specially invariant shear sector. It gives no general regularity result for three-dimensional flows.

## A change of readout

Suppose the parameters are known and bg ≠ 0. Define the reflection M by (Mx)ⱼ = (−1)ʲ⁻¹ x₂₋ⱼ. It fixes the detector input and commutes with the dynamics.

| Available observation | Conclusion | Lean declaration |
| --- | --- | --- |
| q on any nonempty open window | Precisely x(0)+Mx(0), q(0) and p(0) are determined. | `trace_iff` |
| Detector initially at rest, Mx(0) = −x(0) | q and p stay zero. All the band energy persists even with detector damping. | `silent_energy`, `silent_family` |
| q and the signed coefficient x₂ on such a window | The full trajectory is uniquely determined. | `two_traces` |
| q, p and x₂ at finitely many times, starting at rest | Worst-case reconstruction error on the unit sphere is at least one, for any decoder. | `finite_schedule` |
| The same readings, with times chosen from past replies | The bound holds for deterministic policies that stop on the all-zero history. | `adaptive_stop` |
| Three channels on a compact window, with any positive uniform noise allowance | An allowed perturbation can hide a unit band. The zero estimator attains the worst-case bound of one. | `noisy_window` |

For example, x₀ = x₂ = 1 with every other coefficient zero has Mx = −x. It leaves a resting detector still. The adjacent coefficient distinguishes this state from zero immediately. In general, exact differentiation of q yields p, then x₁. Knowing two neighbours lets us solve the recurrence in both directions. Each step asks for another derivative. This is an identifiability argument, with no guarantee of stable inversion.

For a finite schedule, stack the observation maps into one finite-dimensional output. Its kernel contains a unit vector. A deterministic policy that receives only zeros specifies such a schedule along that history. On a compact time interval, continuity in operator norm lets us add a finite net of observations to the stack. The two opposite unit vectors in the kernel can give indistinguishable noisy traces. The input can depend on the tolerance.

`weak_cubic_signals` ties this observation problem to the Galerkin limit. For every positive tolerance, fixed finite window [0,T] and ρ < 1, one unit band gives solutions in **every sufficiently large cube** whose initial band norms exceed ρ and whose three signals all stay below tolerance. This is compatible with convergence for each fixed initial state. A small measurement error need not imply a small error in the inferred state.

## Numerical check

Run `python3 checks/verify_reciprocal.py` with the standard library. The finite check uses a ball |k|² ≤ 1+N² and compares ordered three-dimensional Fourier convolution against a separately implemented chain. The convergence proof above uses cubes. The script checks backreaction, signed external work in a one-way control, the sign ambiguity, onset coefficients and sensitivity to timestep and cutoff.

At g = 0.75, b = 1, ν = 0.02 and γ = 0.12, the largest sampled displacement gap on [0,8] was 1.648 for ω = 0.35 and 1.342 for ω = log 2. The prime frequency has no special advantage in this comparison. The argument works for arbitrary oscillator frequency. It makes no claim about a biological detector, the origin of irreversibility, a Reynolds-number exponent or optimal tuning.
