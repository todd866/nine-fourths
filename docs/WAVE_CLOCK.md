# Transient agreement in a reversible wave

[Regenerative memory](REGENERATION.md) · [Local pattern recovery](LOCAL_RING.md) · [Wave proof](../lean/mathlib/Speculative/Regeneration/WaveClock.lean) · [Information bound](../lean/mathlib/Speculative/Regeneration/ClockCapacity.lean) · [Simulation](../checks/verify_wave_clock.py)

Can a ring of clocks briefly agree when every site follows the same local rule, then recover all the phase differences it started with?

**Yes, with a precise exception.** Consider $p$ sites with $p$ phases each, for an odd prime $p$. Suppose a rule respects rotations of the ring and changes of the common phase origin. One fixed reversible wave can align the displayed phases after $(p-1)/2$ steps for every input except a constant nonzero winding. On the exceptions, no deterministic rule with these two symmetries can produce agreement, even with access to the full input.

In the example below, the initial phases are $0,1,\ldots,30$ around a 31-site ring. That perfect winding never agrees. Changing the phase at site 0 from zero to one breaks the symmetry. Every site then agrees at tick 15.

![Clock readings at five times and the size of the largest agreeing group. One changed phase allows an interval of agreement. The perfect winding always has 31 distinct readings.](wave-clock.svg)

The upper panels subtract the uniform advance of one phase per tick. At tick 480 the original differences are visible again. At tick 961 **the whole device returns**, including its internal wave coordinates. The width of the agreement intervals in the plot depends on the input. The guaranteed times below hold across inputs.

## How the rule works

All arithmetic is modulo $p$. Each site starts with a phase $x_i$. It measures its clockwise difference $d_i=x_{i+1}-x_i$ and places a single pair $(1,x_i)$ in bin $d_i$ of an otherwise empty array $P_i$. Each bin holds a count and a sum of phases. The bin labels refer to differences, so a common rotation of all phases leaves the labels alone.

In a frame rotating with the free clocks, initialise two wave layers to $u_0(i)=P_i$ and $u_{-1}(i)=-P_i$. Each site applies the same update to every component.

$$
u_{t+1}(i)=u_t(i-1)+u_t(i+1)-u_{t-1}(i).
$$

Knowing the current and next layers recovers the preceding layer by subtraction. The circuit uses both neighbours. In the actual [device](../lean/mathlib/Speculative/Regeneration/WaveClock.lean), the free phase advances by one and each bin updates its sum by its count to keep pace. The functions `advance` and `showClock` take no elapsed-time argument. The proof `autonomous_reading` connects this implementation to the rotating-frame equation.

Each site reads the lowest numbered bin with nonzero count. It divides the phase sum by that count in the finite field. If all counts are zero, the site displays its own free clock. This is a modular calculation. No site is designated as a leader.

## Why the wave agrees

The theorem `window` shows that $u_t(i)$ is the sum of the initial packets from $i-t$ through $i+t$, with repeats when the interval wraps. At the first focus, $2t+1=p$, each site has accumulated every packet once. The displayed result depends on the input.

| Initial differences | What the first focus does |
|---|---|
| At least two different increments | Some bin holds between 1 and $p-1$ packets. Its count is invertible and every site reads the same quotient. |
| Every increment is zero | All input phases already agree. The free clocks agree. |
| Every increment is the same nonzero $d$ | The count is $p$, which vanishes modulo $p$. The free clocks retain the winding. |

The last case is unavoidable. On a winding, moving one site is equivalent to shifting every phase by $d$. Any output respecting both transformations must still change by $d$ from one site to the next. A constant output would require $d=0$. The proof `complete` combines that obstruction with the construction. External site labels, asymmetric initial markers and random symmetry breaking would change the question.

## When the phase differences return

For $m=(p-1)/2$, the wave at tick $m+kp$ holds $(2k+1)$ times the common packet sum. For $0\le k<p$ the multiplier is nonzero except at $k=m$. There the current layer vanishes in every bin. The free clocks become visible. Continued forward evolution restores both wave layers at $p^2$.

| Tick on a 31-site ring | Guaranteed observation |
|---|---|
| 15 | All inputs that can align under the symmetry assumptions give a uniform reading. Some agree earlier. |
| $15+31k$, for $k=0,\ldots,30$ except $k=15$ | Thirty scheduled instants of agreement for those inputs, including tick 15. |
| 480 | Every site displays its own initial phase advanced by 15 modulo 31. |
| 961 | Both layers and every free clock are back at their initial values. |

The proof `timeline31` checks this schedule. The wave can supply a moment for a downstream record to be written. A permanent outcome would need a separate record, as in the [reversible loop example](REGENERATION.md#what-survives-when-the-loop-returns-to-its-initial-value).

## How much information must remain hidden?

At the first focus there are $p(p-1)$ nonzero windings, each identifiable from its displayed field. The remaining $p^p-p(p-1)$ inputs divide equally among the $p$ uniform readings by phase symmetry. Every one of those readings therefore has

$$
p^{p-1}-(p-1)
$$

possible initial states. Any extra label that makes the display lossless must have at least that many values. The bound is attained by subtracting the common reading from every initial phase and storing the resulting representative. A winding needs no additional distinction, so it can reuse any of the same labels.

For $p=31$, $2^{148}<31^{30}-30\le 2^{149}$. **Exactly 149 supplementary bits** suffice in a fixed-length binary description if arbitrary encoding is allowed. This counts information conditional on seeing the display. The local wave uses substantially more storage, including a free clock and two arrays of $p$ count/sum pairs at each site. See `lower`, `exact_labels` and `capacity31`.

## Scope and checks

The effect is transient. The model has synchronous discrete steps, a shared orientation, prepared opposite wave layers and exact modular arithmetic. It does not establish attraction from arbitrary hidden states, immunity to drift or spontaneous alignment of biological clocks. A separate [short-arc rule](../lean/mathlib/Speculative/Regeneration/ClockAlignment.lean) propagates the leading phase within the ring diameter for initial phases lying in an open semicircle. Its reversible version uses a finite tape to retain prior phases.

The [local detector](LOCAL_RING.md#reading-relative-delays) can instead recover its target without agreeing on a starting phase at all. This separates the need for a common time origin from the value of retaining temporal order. Neither construction fits a biological data set.

Run from the repository root with the pinned Lean dependencies available.

```sh
python3 checks/verify_wave_clock.py
python3 checks/verify_local_ring.py
(cd lean/mathlib && lake build Speculative.Regeneration)
```

The simulator exhausts all 27 inputs at size three and all 3,125 at size five. It checks the sizes of the sets yielding each reading, both directions of the wave update, phase and site rotations, selected 31-site inputs and all 961 steps of the three illustrated or control trajectories. The general statements come from Lean. The figure is generated from the simulation and is checked on every run.
