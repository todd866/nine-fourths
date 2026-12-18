# Where does the energy go when a detector falls quiet?

A pulse can come back to a cavity, interfere with what stayed behind,
and still leave every fixed finite region at late times. The same
equations also send energy out of every fixed region when run backwards.
Here is one infinite system in which all three assertions hold.

[The finite bands](PRIME_BAND.md) approximate a channel on a chosen
time interval by moving the occupied band higher. Here the initial state,
couplings and labels stay fixed as time grows. The change is in the law
of motion. We add local scattering and transport between occupation
labels. The [free phase recurrence](../lean/mathlib/Unification/HilbertHydrodynamics/FieldReturn.lean) result still applies
to the uncoupled evolution.

## The rule

Take one clock period $T=2\pi/\log 2$ per step. The clock evolves by
$c_p\mapsto c_p e^{-iT\log p}$ and the reading before each tick is $z=\sum_p c_p/p$.
As in [the resonant bath](RESONANT_BATH.md), it receives no feedback.
It is a separate sector, even where its labels coincide with the chain's.

Assign the cavity $x$ to label 2, outward signals $A_j$ to $2j+3$ and
inward signals $B_j$ to $2j+4$, starting at $j=0$. All integers $n\ge2$
occur, including composites. The occupation energy
$L_n=\sum_p v_p(n)\log p=\log n$ gives the phase $U_n=e^{-iT L_n}$.
The value stored at label $n$ is $y_n=\sqrt{L_n}\,a_n$. Thus the
chain energy is $E=\sum_n L_n |a_n|^2=\sum_n |y_n|^2$.

The [local mixer](../lean/mathlib/Unification/HilbertHydrodynamics/ResonantGate.lean)
is $M_z(a,b)=(a-\bar z b,za+b)/\sqrt{1+|z|^2}$. Its inverse is $M_{-z}$.
Use $w_j=1/(j+1)$, $g_j=w_j-w_{j+1}$ and $h_j=g_j/12$.

* Mix $(x,B_0)$ with $M_z$. The first result stays in the cavity and
  the second enters $A'_0$ with phase $U_3$.
* Simultaneously mix $(A_j,B_{j+1})$ with $M_{h_j}$ at every depth.
  The first result enters $A'_{j+1}$ with phase $U_{2j+5}$ and the
  second enters $B'_j$ with phase $U_{2j+4}$.

Every input and output belongs to exactly one pair.
[ChainStep](../lean/mathlib/Unification/HilbertHydrodynamics/ChainStep.lean)
gives an explicit bijection, including for infinite streams.
[ChainClock](../lean/mathlib/Unification/HilbertHydrodynamics/ChainClock.lean)
recovers the previous clock before undoing the step.

## Why the signals leave

Use a bounded directional sum

$$
V=|x|^2+\sum_j \left[w_j |A_j|^2+(3-w_j)|B_j|^2\right].
$$

For arbitrary unit phases and $|h_j|\le g_j/12$ the
[one-link inequality](../lean/mathlib/Unification/HilbertHydrodynamics/ChainEstimate.lean)
and [summation](../lean/mathlib/Unification/HilbertHydrodynamics/ChainDrift.lean) give

$$
0\le V\le 3E,\qquad V-V'\ge |B_0|^2+
\tfrac12\sum_j g_j (|A_j|^2+|B_{j+1}|^2).
$$

The energy $E$ stays constant. Summing the inequality over either
half of a trajectory bounds the total traffic through each fixed link.
The [clock excitation](../lean/mathlib/Unification/HilbertHydrodynamics/PrimeExcitation.lean)
theorem supplies arbitrarily late readings above some positive
magnitude, also for the reflected clock. This forces the remaining
[cavity energy](../lean/mathlib/Unification/HilbertHydrodynamics/ChainDecay.lean)
to tend to zero.

Import `Unification.HilbertHydrodynamics.ReflectingChain`. The
[main theorem](../lean/mathlib/Unification/HilbertHydrodynamics/ReflectingChain.lean)
`HilbertSpine.Chain.reflecting_chain` assumes $\sum_p|c_p|^2=2$,
finite $\sum_p (\log p)|c_p|^2$ and finite chain energy. It proves
nonzero reflection at every depth and the following in both time directions.

* The clock energy and the chain energy are separately conserved.
* Every finite chain cut loses its energy in the limit. Each fixed
  stream coordinate has summable squared magnitude over time.
* The total chain population $\sum_n |a_n|^2$ tends to zero.
  On the tail $n\ge N$ it is bounded by $E/\log N$, and the finite
  prefix tends to zero. [ChainTail](../lean/mathlib/Unification/HilbertHydrodynamics/ChainTail.lean)
  proves the general version for any nonnegative weight tending to zero.

The clock itself can recur. Energy can return to the cavity at intermediate
times. Two-sided decay leaves a choice of preparation or another time
asymmetry to explain a thermodynamic arrow. The proof assumes the routing
and the small-reflection bound. It supplies no microscopic derivation
of either law.

## What depends on the arithmetic?

Set $c_2=\sqrt2$, all other clock entries to zero and $x=1$ with blank
streams. The first reflected signal passes through labels 3 and 4.
At this period $U_4=1$ and $U_3\ne1$. The squared cavity reading at
tick three is strictly larger than if both phases were one. See
[the interference calculation](../lean/mathlib/Unification/HilbertHydrodynamics/ChainInterference.lean)
and [its specialization](../lean/mathlib/Unification/HilbertHydrodynamics/ChainOccupation.lean).
Theorems `first_echo` and `loaded_transport` use the same preparation.
Changing phases changes the interference. The escape bound even holds
with all propagation phases set to one.

Run `python3 checks/verify_reflecting_chain.py` from the repository root.
The [numerical check](../checks/verify_reflecting_chain.py) gives 0.309494
and 0.281382 for the two readings. A hard wall four sites away first
changes the complex cavity amplitude at tick nine. In a separate
256-step run the wall is beyond reach. Energy in the cavity and the
first two sites in each direction falls from 0.68 to about
$9.1\times10^{-11}$. Total chain energy stays at 0.69. The inverse reconstructs
the starting clock and all amplitudes without storing the driving sequence. These finite
computations check the implementation. The limits come from the proofs.

## A smooth detector from the extended Riemann proof

A detector with a sharp cutoff is only one way to measure local energy.
Take a Gaussian-smoothed interval of width $b\ge0$, variance $v>0$ and
fixed left endpoint $c$. For any nonnegative stream energy profile
$f_t(j)$ with bounded total and $f_t(j)\to0$ at every fixed site,

$$
\sum_j f_t(j)\,W_{b,v}(L_j-c)\longrightarrow0
\quad\text{when }L_j\longrightarrow+\infty .
$$

Here $W_{b,v}(x)$ is the integral of the centered Gaussian density from
$x-b$ to $x$. The window weight is bounded by the Gaussian tail
above $x-b$. This tail tends to zero. Apply the same weighted limit to
each direction of the chain with $L_j=\log(2j+3)$ or $\log(2j+4)$.
The cavity contribution already tends to zero. The window stays fixed throughout. A detector tracking the signal is a different
experiment.

This optional check uses the
[upstream Gaussian kernel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Kernel.lean)
and the integrability of its density. It needs no assumption on zeta
zeros. The repository builds on Lean 4.36.0. For a separate check on
upstream Lean 4.34.1, put the following block in GaussianEscape.lean.
Immediately after the imports, insert the contents of
[ChainTail.lean](../lean/mathlib/Unification/HilbertHydrodynamics/ChainTail.lean)
without its first import line, followed by `end` to close its section.
The three reports cover the shared limit argument and the two window
results. The main library has no dependency on the upstream repository.

```lean
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace PrimeJoins
open Filter Topology MeasureTheory Set
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

theorem window_decay {b v : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (c : ℝ)
    {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) :
    Tendsto (fun j => weight b v (L j - c)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => L j - c - b) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (r+b+c))] with j hj
    linarith
  have h : Tendsto (fun j => ∫ x in Ioi (L j - c - b), density v x) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero ht
  refine squeeze_zero (fun _ => weight_nonneg hb _ _) (fun j => ?_) h
  rw [weight_eq, intervalIntegral.integral_of_le (sub_le_self _ hb)]
  exact setIntegral_mono_set (integrable_density hv).integrableOn
    (Eventually.of_forall fun _ => density_nonneg _ _)
    (Eventually.of_forall fun _ hx => hx.1)

end PrimeJoins

#print axioms PrimeJoins.window_decay

namespace PrimeJoins
open Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

theorem gaussian_escape {f : ℕ → ℕ → ℝ} {M : ℝ}
    (hf : ∀ t j, 0 ≤ f t j) (hs : ∀ t, Summable (f t)) (hm : ∀ t, ∑' j, f t j ≤ M)
    (hl : ∀ j, Tendsto (fun t => f t j) atTop (𝓝 0))
    {b v : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (c : ℝ)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun t => ∑' j, weight b v (L j - c) * f t j) atTop (𝓝 0) :=
  HilbertSpine.Chain.weighted_escape hf hs hm hl
    (fun _ => weight_nonneg hb _ _) (window_decay hb hv c hL)

end PrimeJoins

#print axioms PrimeJoins.gaussian_escape
```
