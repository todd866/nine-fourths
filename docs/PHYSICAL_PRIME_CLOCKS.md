# Prime clocks in physical time

The shear spectrum gives an arithmetic function of a spatial operator. To turn a prime logarithm into a clock frequency, a model must also specify which state evolves, what supplies its phase rate and how the phase is read. We tested two fluid models and worked out a separate electrical system that supplies those ingredients.

## A mechanism with a change-of-geometry test

Consider a homogeneous conducting annulus with circular electrodes, steady radial current and negligible probe loading. We assume the same current crosses every circle between the electrodes. Since the perimeter is proportional to the radius, the local radial current density and voltage gradient are proportional to 1/r. The voltage difference from a reference radius r₀ to a tap at n r₀ is therefore C log n. The derivation assumes uniform conductivity and concentric symmetry. [Radial resistance of a Corbino disk, equation 15](https://arxiv.org/pdf/1502.00502#page=9)

Suppose separate ideal, identically calibrated channels apply these voltage differences across Josephson junctions while preserving the tap voltages. For a DC voltage difference ΔV, the AC Josephson law gives angular phase rate Ω = (2e/ℏ) ΔV. For taps at n r₀ with 1 ≤ n ≤ R/r₀, the rate is Ωₙ = κ C log n, where R is the outer radius and κ = 2e/ℏ. If κ C ≠ 0 and the taps at 2, 3, 4 and 6 are in range, the coupled model predicts

$$
\frac{\Omega_3}{\Omega_2}=\frac{\log 3}{\log 2},\qquad
\Omega_4=2\Omega_2,\qquad \Omega_6=\Omega_2+\Omega_3.
$$

Changing the current geometry produces a distinct result with the same taps and conversion. A uniform strip gives a voltage drop proportional to n−1, so the ratio is 2. Concentric spherical electrodes in a homogeneous medium give a drop proportional to 1−1/n, so the ratio is 4/3. Primes identify multiplicatively independent choices of radius, and the composite taps provide checks that can fail even when two primary peaks agree. A finite-volume calculation using only the radial cross sections and common conductivity gives ratios 2.000000, 1.584964 and 1.333335 at its finest mesh for the strip, annulus and sphere. The Josephson relation has been measured independently. The combined tap-and-junction arrangement here is an ideal model. [Josephson voltage–frequency relation](https://nvlpubs.nist.gov/nistpubs/jres/095/jresv95n3p219_A1b.pdf#page=1) · [Annular voltage proof](../lean/mathlib/Unification/AnnularVoltageClock.lean) · [Independent radial network calculation](../check/verify_annular_clocks.py)

The general mathematical condition is explicit. If a continuous signed phase rate on positive dimensionless scales satisfies Ω(ab) = Ω(a) + Ω(b), Lean proves Ω(x) = Ω(e) log x. If Ω(2) ≠ 0, then Ω(x)/Ω(2) = log x / log 2 for every x > 0. Taking half the logarithm of the torus shear eigenvalue n² produces the same generator on those modes. Its time evolution has prime phases and two distinct prime modes have no nonzero common return. In the electrical example, Lean derives the logarithmic voltage drop from the assumed flux law r V′(r) = C in the interior of the annulus. In the fluid model, replacing its generator with a logarithm is an additional physical premise. [Scale-composition theorem](../lean/mathlib/Unification/ClockScaleComposition.lean) · [Logarithmic shear evolution](../lean/mathlib/Unification/ShearClockGenerator.lean)

## A fluid with two exact physical frequencies

On the periodic square, set horizontal velocity to one and vertical velocity to g(x−t), where g(z)=sin(2z)/2+sin(3z)/3. Lean checks incompressibility and both Euler momentum equations at constant pressure. The curl at a fixed point is cos(2(x−t))+cos(3(x−t)). The frequencies therefore have ratio 3/2. At the origin the full period group is 2π times the integers. Multiplying the drift speed rescales both angular frequencies together. [Continuous Euler solution and fixed sensor](../lean/mathlib/Unification/AdvectedEulerSensor.lean)

## The nonlinear fluid test

We committed the detector specification and both geometry predictions at e5bed033 before collecting the four time series. The observable is a single reconstructed vorticity value at (π/5,π/7) in the seven by seven Euler–Zeitlin flow. Each geometry uses the same initial state, two consecutive, nonoverlapping time windows and two numerical steps. The transported Euler and injected-log calibration signals pass the prescribed discrimination in both windows. [Frozen protocol](PRIME_TIME_PROTOCOL.md) · [Detector implementation](../check/test_prime_clock_time.py) · [Time integrator](../check/torus_time_flow.py)

Both geometries were unresolved. The maximum relative enstrophy drift on the coarse square and rectangular runs was 7.36×10⁻⁵ and 5.80×10⁻⁵ respectively, exceeding the 3×10⁻⁵ threshold. The fine runs passed the invariant checks, but the dominant peak frequencies changed with the time window and the integration step. At step 1/64, the two half-window ratios were 1.875 and 1.500 on the square, and 1.103 and 1.242 in the rectangular comparison. [Primary diagnostic record](../check/prime_clock_time_results.json)

After recording that decision, we specified one sensitivity run per geometry at step 1/128, with the original 1/64 runs retained. The new maximum enstrophy drifts were about 6×10⁻⁸, and all four sensitivity trajectories passed both conservation checks. Neither geometry produced a pair stable across the two windows and steps. This observable supplies no reproducible detection of the candidate ratio under these conditions. The test covers the leading resolved lines within the specified band. [Sensitivity rule](PRIME_TIME_PROTOCOL.md) · [Refined diagnostic record](../check/prime_clock_time_refinement.json)

## Does a record of physical time explain the Riemann zeros?

The prime-gas Hamiltonian has energies log n, giving a partition trace equal to ζ(β) for β>1. In the richer Bost–Connes system, the evolution of the isometry $\mu_n$ is $\sigma_t(\mu_n)=n^{it}\mu_n$. Consequently the correlation $\varphi(\mu_n^*\sigma_t(\mu_n))$ is $n^{it}$ in every normalized state. The model has a unique equilibrium state for 0<β≤1 and symmetry-related extremal equilibria for β>1. The restriction to the prime-oscillator algebra already has a unique equilibrium at each positive β. The additional arithmetic observables allow the phase selection to be detected. This distinguishes a record of which phase was selected from a record of elapsed time. [Bost and Connes, Theorem 5 and Proposition 8](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/CONNES/1994-1998/M_95_38/M_95_38_web.pdf) · [Connes and Rovelli on state-defined time](https://arxiv.org/abs/gr-qc/9406019)

Consider adding two finite systems at gap log 16 with upper-level degeneracies 2 and 8, and one ground state each. Their Gibbs factor is $A(s)=(1+2\cdot16^{-s})(1+8\cdot16^{-s})$. Its 27 states preserve the entire set of energies. Adding $j\log16$ to $\log n$ gives $\log(16^j n)$, already present in the original gas, and the ancillary ground state retains every original level. Their multiplicities change. For example, the energy $\log16$ has eleven states in the combined system and one in the original. The partition trace for the combined gas is ζ(s)A(s) on Re(s)>1. Since A(1)=27/16 the location and order of the pole at one are preserved. The completed factor $16^{s-1/2}A(s)$ equals $16^{s-1/2}+5/2+16^{1/2-s}$, which is invariant under s↦1−s. Yet A(s) vanishes at 1/4+iπ/log 16 and 3/4+iπ/log 16. Thus the ordinary prime modes, convergence threshold and completed symmetry can coexist with off-line zeros. Only the local Euler factor at 2 changes. This is a comparison system with different state multiplicities. [Finite Gibbs control](../lean/mathlib/Unification/PrimeGasControl.lean)

To explain RH using records, the selection of observable states would have to do more. One precise target is a physical squared norm that equals the specific Weil quadratic form for ζ on every admissible test function, including the finite primes and the archimedean contribution. A derivation would have to identify the state multiplicities that enter that equality, account for the modified local factor in the control, and obtain positivity independently of an imported RH theorem. [Connes and Consani on Weil positivity](https://arxiv.org/abs/2006.13771) · [Guide to the verified RH proof](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)

## Reproduce

Run the default Lake build in ontology/formal-mathlib. From the authoring repository root, run the commands below with a Python environment that has NumPy.

```sh
python3 checks/test_prime_clock_time.py
python3 checks/test_prime_clock_time.py --refine-record checks/prime_clock_time_results.json
python3 checks/verify_annular_clocks.py
```
