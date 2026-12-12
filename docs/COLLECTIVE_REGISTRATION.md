# When can a reversible clock bank write a record?

[Lean source](../lean/mathlib/Unification/CollectiveRegistration.lean) · [Slow combinations](../lean/mathlib/Unification/SlowCombinations.lean) · [Prime frequency gaps](../lean/mathlib/Unification/PrimeClockGap.lean)

Consider three free clocks at 1, ½ and ¼ cycles per unit. The first clock completes one turn at time 1. Their eight subset frequencies are spaced ¼ apart, so the closest slopes need four units to accumulate a relative turn. A reader waiting for every pair can first write at time 4. It can then write at 8, 12 and so on. All clocks continue to run throughout.

## The registration rule

The whole evolves by translation of its unwrapped phases, in turns. Running for the negative parameter reverses the change. A subset label S has frequency equal to the sum of the frequencies it contains. Multiplying the corresponding unit phasors adds their phases. The empty label supplies the zero reference.

The reader tracks **accumulated relative travel** from a common start. A full write requires every pair of distinct subset labels to have accumulated at least one turn relative to one another. This is an ideal beat counter. It has access to the winding history. An instantaneous measurement of the phases modulo one turn cannot supply that information. At the very instant of a one-turn difference two initially aligned phasors coincide again.

The first write time T is the reciprocal of the smallest absolute frequency gap. The q-th write occurs at qT. The gate follows from the frequencies and the one-turn criterion. No fixed sampling interval or dimension-dependent delay is supplied to the flow.

## What Lean proves

| Declaration in Unification.CollectiveRegistration | Claim |
|---|---|
| `flow`, `flow_add`, `relative_travel` | A bijection evolves all phases simultaneously. Travel between two subset phases is elapsed parameter times absolute frequency gap, independent of starting phases. |
| `resolution_budget` | For **any** m ≥ 2 selected labels with at least r relative turns between each pair, r(m−1) ≤ tNF when all N rates lie in [0,F] and t ≥ 0. |
| `full_delay` | Requiring all labels gives r(2ᴺ−1) ≤ tNF. This uses the existing closest-pair theorem. |
| `first_write` | When all subset sums differ and N > 0, a strictly positive finite T exists. Readiness for r turns is equivalent to rT ≤ t for nonnegative t. |
| `prime_labels`, `prime_clock` | A common positive multiple of the logarithms of distinct primes has distinct subset sums. Use a multiplier of 1/(2π) for angular rates log p. The first full write satisfies 2ᴺ−1 ≤ TNF. |
| `ticks`, `prime_record` | The integer count is floor(t/T). The q-th threshold has been reached exactly when the count is at least q. Total writes times (2ᴺ−1) are bounded by tNF. |
| `ready_tail`, `extension_wait` | Adding one channel while retaining the previous rates can only preserve or postpone the first full write. Strict delay at every extension is not asserted. |
| `record_silence` | Before tNF reaches 2ᴺ−1, a downstream record determined solely by a counter obeying the budget remains at its initial value. |
| `local_tick`, `local_before_full` | A unit-frequency channel finishes a turn at t = 1 even when NF < 2ᴺ−1 prevents a full write by then. |

## How the one-bit reader works

[CollectiveCut.lean](../lean/mathlib/Unification/CollectiveCut.lean) instantiates the repository’s [reversible whole and finite cut](../lean/mathlib/Unification/TimeFromReversibleWhole.lean). The observation function receives the phase vector. The initial vector and required travel are fixed detector parameters. It has no elapsed-time input. Its one writable bit reports whether the threshold has been reached. The phases retain winding information, and the ideal detector may compare exponentially many labels.

- `bank_iterate` identifies k reversible steps of size d with translation by kd.
- `record_iff` proves that the stored bit after k+1 observations is true exactly when the relative travel condition holds at kd. The first observation is at zero.
- `registered_delay` transfers the exponential bound to this stored bit.
- `prime_event` proves eventual detection at every positive sampling interval for scaled distinct log primes.

For one turn the bit remains true after detection. The integer tick count comes from testing successive thresholds. A single latched bit alone does not store that count. Sampling can delay discovery of a crossing until the next sample. The mathematical reader assumes exact real comparisons and an externally fixed reference.

## Why this goes beyond one slow beat

An isolated slow mode could be ignored. The partial-reader bound applies even when the reader chooses its labels after inspecting the entire spectrum. In a window t, at most 1 + tNF labels can meet the pairwise one-turn requirement. Keeping at least half the labels therefore takes at least (2ᴺ⁻¹−1)/(NF) for N ≥ 2 and F > 0. At fixed bandwidth cap the lower bound grows exponentially up to the linear factor. If F varies, keep its dependence on N. A bank re-normalised at each size need not preserve the old frequencies.

Primes ensure the full reader eventually writes. Exact collisions would block it forever. Other noncolliding families also work. Bounded bandwidth and the number of labels drive the delay. The elementary clocks provide N phase coordinates. The 2ᴺ labels are combinations, not independent degrees of freedom.

## Can the delay follow without requiring a full turn?

[Robust registration](ROBUST_REGISTRATION.md) derives a separate bound from indistinguishable noisy histories. Even if the reader can use the entire trace and needs only one bit, some membership questions require a long wait.

## Where the physical hypothesis begins

The theorem concerns one readout rule. A biological discharge that answers a local question need not resolve the entire spectrum. For a proposed tissue or physical record, identify the relations the event must distinguish, the phase reference, the required travel and the available bandwidth. An independent trigger can bypass the bound.

The [spacetime bridge](../lean/spacetime-bridge/README.md) studies the order of recorded events and gives a Minkowski example. Here a counter can index a record of any type, including four coordinates. Neither the dimension of spacetime nor the claim that every physical event uses this gate follows from the clock calculation. The flow is reversible. The external counter uses elapsed parameter from a chosen origin. Its hardware, energy cost, back-action and the emergence of that origin are outside this model.

## Check the proofs

From `lean/mathlib` with the pinned dependencies available, run

```sh
lake build Unification.CollectiveCut
lake env lean Unification/CollectiveRegistration.lean
lake env lean Unification/CollectiveCut.lean
```

The source ends with a dependency query for each theorem. The module is imported by `Unification.lean`.
