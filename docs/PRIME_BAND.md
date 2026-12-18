# When a closed band looks like an open channel

A cavity can lose energy to a band of oscillators even though the step
is invertible and the combined energy stays constant. Can the
[resonant channel](RESONANT_BATH.md) arise from oscillators with the
actual prime occupation energies? For its cavity readings the answer
is yes, over each fixed observation interval, with a specified coupling
and a sequence of preparations that moves up the spectrum.

The order of the experiments matters. Keep any one finite band and the
free port signal revives arbitrarily late. Prescribe a finite observation
interval first and move the band high enough, and every positive-time
free return in that interval becomes small. The coupled cavity then
approaches the response of the open channel.

## One turn of a prime clock

Fix a prime $r$, take $N=r^m$, and keep every integer $N<n\le rN$.
Each integer labels a multi-prime occupation. Its
[energy](../lean/mathlib/Unification/Primes.lean) is
$E_n=\sum_p v_p(n)\log p=\log n$. These labels include composites.
At the reference sampling period $T=2\pi/\log r$, the free phase is

$$
 \lambda_n = e^{-iT\log n}=e^{-iT\log(n/N)}.
$$

The carrier disappears because $T\log N=2\pi m$. The logarithm turns
a product into a sum and the period identifies the endpoints.
This calculation uses the exponential law and periodicity alone.

Choose $H_m=\sum_{N<n\le rN}1/n$, energy shares $\mu_n=1/(nH_m)$
and a port profile $A_n=\sqrt{\log(r)\mu_n/E_n}$. A pulse arriving
at tick $a$ has amplitude $A_n\lambda_n^{-a}y$ on level $n$. The
[energy identity](../lean/mathlib/Unification/HilbertHydrodynamics/BandEnergy.lean)
gives it energy $\log(r)|y|^2$, while its ordinary squared norm
is at most $|y|^2/m$ for $m>0$. Moving energy to high levels lets
a small ordinary norm carry a finite energy. The construction changes
the band, the preparation and the coupling profile with $m$.

The free return amplitude is a finite Fourier sum. For each fixed
integer $k$, [quadrature](../lean/mathlib/Unification/HilbertHydrodynamics/BandQuadrature.lean)
and [integration](../lean/mathlib/Unification/HilbertHydrodynamics/BandIntegral.lean)
give the [moment limit](../lean/mathlib/Unification/HilbertHydrodynamics/BandMoments.lean)

$$
 K_m(k)=\sum_n\mu_n\lambda_n^k
 \longrightarrow \frac{1}{\log r}\int_1^r e^{-ikT\log u}\frac{du}{u}
 =\mathbf{1}_{k=0}.
$$

The weighting matters. Uniform energy per integer instead gives
$(r-1)^{-1}\int_1^r u^{-iT}\,du=1/(1-iT)$ after one turn. This
comparison is an elementary calculation and a numerical control.
The harmonic profile samples the phase circle uniformly in the limit.
Other spectra with the same limiting phase distribution could give the
same response. Observing this cancellation alone cannot identify primes.

### How much of this weighting is a choice?

Here is a converse argument on paper. Suppose a limiting probability
density $w(u)$ on $(1,r]$ gives zero free response at every positive
integer tick. Under $s=\log u/\log r$ the density on the unit interval
is $g(s)=\log(r)\,r^s w(r^s)$. Those responses are its Fourier
coefficients. The negative coefficients also vanish by conjugation
and the constant coefficient is one. By
[uniqueness for integrable Fourier series](https://math.mit.edu/classes/18.103/outline.pdf),
$g=1$ almost everywhere. So $w(u)=1/(u\log r)$ almost everywhere.

Thus a single turn and perfect cancellation at all delays fix the
limiting density. They leave many choices for the individual discrete
weights. With multiple turns there is more freedom still. Levels
$\log n$ and $\log(nr^j)$ differ by whole turns at the sampling time.
Only the total weight at each sampled phase enters the return kernel.
One can split any level's weight between $n$ and $rn$ without changing
a single sampled moment, even though the energy levels differ. This is
a sampling ambiguity, also called aliasing.

## Where the energy goes

Write the physical amplitudes as $A_n s_n$. A free step rotates them
and preserves each level's energy. Exchange enters through the chosen
[collision](../lean/mathlib/Unification/HilbertHydrodynamics/BandCollision.lean).
At tick $t$ set $b=\sum_n\mu_n s_n$ and obtain $(x',q)$ by applying the
[lossless mixer](../lean/mathlib/Unification/HilbertHydrodynamics/ResonantGate.lean)
to $(x,b)$ with prime detector value $z_t$. Update

$$
 s'_n=\lambda_n(s_n+q-b).
$$

Undo the phases, read the mean $q$, apply the mixer with $-z_t$ and
restore the old mean. The cavity and the retained sites evolve
independently of values outside the band, in both directions. The
representation uses functions on all natural indices for convenience.
The controlled step preserves exactly

$$
  \log(r)|x|^2+\sum_n E_n |A_n s_n|^2.
$$

The clock supplies the same control schedule at every cutoff. Its
modes receive no feedback. The interaction conserves this weighted
energy and need not preserve unweighted population. The model supplies
no microscopic Hamiltonian for the coupling.

For a delay $k\ge0$, write $B(k)=\sum_n\mu_n\lambda_n^k s_n$. The
exact one-step identity $B'(k)=B(k+1)+K_m(k+1)(q-b)$ isolates the
return of the latest emission. For fixed $k$ that last term vanishes
as the band moves up, provided the port and cavity amplitudes converge.
[Induction](../lean/mathlib/Unification/HilbertHydrodynamics/BandLimit.lean)
propagates this convergence at every fixed time from convergence of
the initial readings. A pulse and the blank field satisfy the premise.

## Four conclusions with different quantifiers

[BandTransport.lean](../lean/mathlib/Unification/HilbertHydrodynamics/BandTransport.lean)
combines the results in the namespace HilbertSpine.Band.

* **delayed_return**. For any tolerance between zero and one, the
  first positive tick at which $K_m$ comes that close to one eventually
  exceeds any fixed horizon. [Free returns](../lean/mathlib/Unification/HilbertHydrodynamics/BandReturn.lean)
  still occur arbitrarily late at each fixed $m$. This is a statement
  about the free port, with no claim of recurrence of the coupled cavity.
* **cavity_limit**. At every fixed tick, a pulse with fixed arrival
  time and amplitude gives the same limiting cavity reading as the
  channel. Zero amplitude covers blank input.
* **iterated_escape**. For a clock with $\sum_p|c_p|^2=2$, the inner
  limit as $m\to\infty$ of the cavity energy exists at every fixed tick.
  Taking time to infinity afterwards gives zero. There is no
  uniform-in-time estimate or assertion about reversing these limits.
* **finite_arrival**. For the same clock there is a fixed positive gap
  in the next cavity squared amplitude. At arbitrarily late horizons
  two pulses of energy $\log r$ each can make all earlier complex
  cavity readings agree to any prescribed positive tolerance and still
  exceed the gap. The arrival times and phase can depend on the horizon.
  The cutoff can also depend on the tolerance.

The last result separates finite measurement precision from exact
indeterminacy. The finite dynamics assigns a unique next state given
the full state and control. It does not imply a discontinuity, an
intrinsic time direction, or permanent escape for a fixed initial
vector under [pure phase evolution](../lean/mathlib/Unification/HilbertHydrodynamics/FieldReturn.lean).

## Numerical check

Run `python3 checks/verify_log_band.py`. The
[control](../checks/verify_log_band.py) uses $r=2$ and the same
[clock and mixer](../checks/verify_resonant_bath.py) with primes 2, 3
and 5 for 16 ticks. It checks energy at each step, reverses the
trajectory, and compares the complex cavity histories with the channel.

| Modes | Max error, blank | Max error, pulse | Max past difference | Next squared-amplitude gap |
| ---: | ---: | ---: | ---: | ---: |
| 32 | 0.104739 | 0.103320 | 0.042822 | 0.736400 |
| 512 | 0.005106 | 0.005031 | 0.002538 | 0.752400 |
| 8192 | 0.000318 | 0.000313 | 0.000158 | 0.753355 |

The first two errors compare a blank band and a positive pulse at tick
5 with their respective limiting trajectories. The last two columns
compare a negative pulse at tick 5 with a positive pulse at tick 6.
The past includes the initial state of the cavity and all readings
through time 5. The next reading follows collision 5, at time 6.
The ideal gap is 0.753419. The observed refinement is specific to these
cutoffs. At 2048 modes the one-turn overlap magnitudes are 0.000176
with the harmonic profile and 0.109653 with flat energy per integer.

## A reusable result from the extended Riemann hypothesis proof

The [prime-sum argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L690-L704)
also works with translates separated by one logarithmic period. We can
use its [Gaussian window estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Kernel.lean#L133-L149)
directly. Set $b=\log r$ and $t=T$. All levels $x+jb$ have the same
sampled phase. A detector that weights each level with a Gaussian
smearing of a width-$b$ interval assigns total weight at most one to
any finite set of those levels. The phases coincide, so the
magnitude of the weighted sum is exactly the sum of the weights.
There is no cancellation within this family. This bound uses no hypothesis
about zeta zeros. It assumes the specified window and unit signals.

This optional example uses the upstream checkout above and its Lean
4.34.1 toolchain. The band modules build on Lean 4.36.0 independently.

```lean
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel

noncomputable section
namespace PrimeJoins
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

def phase (t x : ℝ) : ℂ := Complex.exp (↑(-(t*x)) * Complex.I)

theorem alias_phase {t b : ℝ} (ht : t*b = 2*Real.pi) (x : ℝ) (j : ℤ) :
    phase t (x + j*b) = phase t x := by
  unfold phase
  have e : -(t*(x + j*b)) = -(t*x) + (-j : ℤ) * (2*Real.pi) := by
    rw [← ht, Int.cast_neg]
    ring
  rw [e, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_assoc, Complex.exp_int_mul]
  simp [Complex.exp_two_pi_mul_I]

theorem alias_bound {t b v : ℝ} (ht : t*b = 2*Real.pi)
    (hb : 0 ≤ b) (hv : 0 < v) (x c : ℝ) (s : Finset ℤ) :
    ‖∑ j ∈ s, (weight b v (x + j*b - c) : ℂ) * phase t (x + j*b)‖ =
      ∑ j ∈ s, weight b v (x-c + j*b) ∧
    (∑ j ∈ s, weight b v (x-c + j*b)) ≤ 1 := by
  refine ⟨?_, weight_periodic_sum hb hv (x-c) s⟩
  have arrive (j : ℤ) : x + j*b - c = x-c + j*b := by ring
  simp_rw [alias_phase ht, arrive]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => weight_nonneg hb _ _)]
  have unit : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [unit, mul_one]

end PrimeJoins

#print axioms PrimeJoins.alias_phase
#print axioms PrimeJoins.alias_bound
```
