# How much evidence can a long record accumulate?

In the [reversible octave cascade](HARMONIC_CASCADE.md), observe the
energy of the fundamental once per cycle. The [exact record theorem](BOUNDARY_READOUT.md)
identifies an aligned initial state with unit fundamental given its
entire noiseless future. Here we ask how different those records have
to be when the hidden states are far apart.

Use the same two-pulse preparation as in the detector example. The
first mode has amplitude one. A second unit amplitude goes in the
odd mode of cell $r$, at index $2r+1$. Every other mode is empty.
The total energy is two. For $r>k$, finite propagation gives the
same raw readings through tick $k$ for every such placement.

## Can small differences accumulate?

Remove the floor. Let $R_n,S_n$ be two raw records from aligned
preparations with unit fundamental that agree through tick $k$.
At each tick we may apply the same scalar response $g_n$ to both.
Require $|g_n(u)-g_n(v)|\le |u-v|$. The identity is one choice.
Then the [total squared difference](../lean/mathlib/Unification/HilbertHydrodynamics/BoundarySignal.lean)
over **all future samples** satisfies

$$
 \sum_{n=0}^{\infty} |g_n(R_n)-g_n(S_n)|^2 \le \frac{1}{k+1}.
$$

Indeed the denominator of the lower output gives
$R_{n+1}\le R_n/(1+R_n)$ on nonnegative inputs. Induction bounds
both readings between zero and $1/(n+1)$. Their difference in absolute
value has that same upper bound. For $n>k$ its square is at most
$1/n-1/(n+1)$. The [series proof](../lean/mathlib/Unification/HilbertHydrodynamics/BoundarySeries.lean)
telescopes this inequality and also establishes summability.

Place the second unit pulse at either odd mode $2r+1$ or $2s+1$,
where $r,s>k$ are distinct cell indices. The states differ by a full unit
in one coordinate. Their raw records must eventually differ. Yet the
total squared difference can be made arbitrarily small by taking $k$
large, even with every tick available. Thus the inverse from raw records
in the $\ell^2$ norm to states in the $\ell^2$ norm cannot be uniformly
continuous on these preparations. The numerical bound is conservative.

### What a noisy instrument could decide

Here is a statistical consequence by hand. Give the two preparations
equal prior probability. Consider any finite observation horizon, one
sample per tick, and add independent Gaussian noise with the same
standard deviation $\sigma>0$ to each response. For two known mean
vectors separated by Euclidean distance $d$, the optimal error probability
is $\Phi(-d/(2\sigma))$, where $\Phi$ is the standard normal distribution
function. Projecting onto the line between the two means gives two
one-dimensional Gaussians separated by $d$, with the optimal threshold
at their midpoint. Coincident means give error $1/2$. See
[Gallager, §8.3](https://ocw.mit.edu/courses/6-450-principles-of-digital-communications-i-fall-2006/f6c75b427b022503f5c605db7de4d46f_book_8.pdf#page=11).

The theorem bounds $d$ by $1/\sqrt{k+1}$ for every such horizon.
Hence even the best test has error at least
$\Phi(-1/(2\sigma\sqrt{k+1}))$. For fixed positive noise this lower
bound approaches chance as the alternative pulse locations move out.
The result assumes one preparation, a fixed schedule of scalar responses
and a single noisy measurement per tick. It allows neither repeated
runs of that preparation nor direct measurements of higher modes.

## Checking the result

Import `Unification.HilbertHydrodynamics.BoundarySignal` for the
oscillator theorem. The main declarations in `HilbertSpine.Harmonic`
are `read_envelope`, `signal_after_agreement` and `weak_signal`.
Run [the control](../checks/verify_boundary_signal.py) with
`python3 checks/verify_boundary_signal.py`. It tests five finite
horizons at 160 and 220 digits, with both the raw response and
$R/(1+R)$ on nonnegative readings. Only the proof covers the infinite sum.

## A smooth detector from the ERH proof

The [Gaussian kernel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Kernel.lean#L110-L116)
from the extended Riemann hypothesis project supplies a time-dependent
response with the required sensitivity. It integrates a Gaussian
density from $x-c_n-b_n$ to $x-c_n$ for input $x$, window width $b_n$
and center parameter $c_n$. In dimensionless units, for variance $w_n$
at least one, `weight_lipschitz` gives the needed estimate. This is a
deterministic response. The independent noise in the testing calculation
is a separate assumption. No location of a zeta zero is used.

The main proofs run on Lean 4.36.0. For the optional application on
upstream Lean 4.34.1, use the linked revision of the upstream project.
In its Lean source directory, create GaussianSignal.lean from this block.
Immediately after the imports insert [BoundarySeries.lean](../lean/mathlib/Unification/HilbertHydrodynamics/BoundarySeries.lean)
without its first import line, followed by `end` to close its section.
With the upstream dependencies in place run
`lake build +OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel`
and `lake env lean GaussianSignal.lean`. The example takes the two
envelopes and the matching prefix as hypotheses. The main proof
establishes them for the oscillator trajectories.

```lean
import Mathlib
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel

noncomputable section
namespace PrimeJoins
open HilbertSpine.Harmonic
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

theorem gaussian_signal {k : ℕ} {u v : ℕ → ℝ}
    (hu : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) (1 / (n+1 : ℝ)))
    (hv : ∀ n : ℕ, v n ∈ Set.Icc (0 : ℝ) (1 / (n+1 : ℝ)))
    (he : ∀ n, n ≤ k → u n = v n) (b c w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) :
    let g := fun (n : ℕ) (x : ℝ) => weight (b n) (w n) (x - c n)
    Summable (signalGap g u v) ∧ (∑' n, signalGap g u v n) ≤ 1 / (k+1 : ℝ) := by
  apply signal_bound _ hu hv he
  intro n x y
  simpa only [sub_sub_sub_cancel_right] using
    weight_lipschitz (hw n) (b n) (x - c n) (y - c n)

end PrimeJoins

#print axioms PrimeJoins.gaussian_signal
```
