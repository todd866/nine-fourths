# How long before a relation can be read reliably?

[Lean source](../lean/mathlib/Unification/RobustRegistration.lean) · [Reversible clock and one-bit cut](COLLECTIVE_REGISTRATION.md)

Suppose 4,096 clocks contribute to one signal. A reader wants a single bit. Was clock 17 present? Answering this can require distinguishing two combinations that are almost indistinguishable for a long time. Other bits may be easy. The bound below counts how many such questions can be reliably answered.

## What information reaches the reader?

There is one unknown subset S of N clocks. Its tone has frequency ν(S) equal to the sum of the selected frequencies. This is the phase of a product of phasors, not a linear superposition of separate signals. The reader knows the dictionary, observes a phase increment from a common origin, and may use the complete history up to time t. At every instant z between 0 and t,

    |y(z) − z ν(S)| ≤ ε.

Here ε ≥ 0 is a fixed error allowance in turns. Reliability means a correct answer for **every** subset and **every** permitted error history. Errors may remain correlated over the entire interval. No assumptions about a particular estimator, sample rate, computational cost or full turn enter the proof.

## Where the delay comes from

Take two subsets S and U requiring different answers. At time t their ideal increments differ by t |ν(S) − ν(U)|. If this is at most 2ε, the trace halfway between them stays within ε of both for the entire interval. Any decoder receives the very same trace in two situations where it must give opposite answers. This proves impossibility even at equality.

Conversely, if every pair with different answers is separated by more than 2ε, the final observation alone determines the answer. Every compatible explanation gives the same answer. This proves the exact worst-case criterion in `canRead_iff`. The answer can be one bit, a subset label or any other function of S.

This argument avoids the one-turn assumption of the earlier collective detector. The price is a specific observation model and a worst-case reliability requirement.

## From two histories to many dimensions

| Lean theorem | Consequence |
|---|---|
| `common_history` | Constructs a single observed trajectory compatible with both inputs. |
| `canRead_iff` | Characterises which questions are reliably decidable. |
| `answer_budget` | With rates in [0,F], m distinct required answers imply 2ε(m−1) ≤ tNF for m ≥ 2. |
| `hard_bit` | For N > 0 some fixed clock requires tNF > 2ε(2ᴺ−1) before its membership is reliable. Its identity depends on the bank, independently of the reader, time and error. |
| `readable_channels` | If m > 0 distinct clocks each admit a reliable membership decoder, then tmF > 2ε(2ᵐ−1). Restrict the unknown subset to those m clocks and apply the hard-bit result there. |
| `prime_recovery` | For scaled logarithms of distinct primes and fixed finite ε, all questions eventually become reliably decidable from the unwrapped trace. |
| `via_sensor` | Any deterministic processing of the noisy trace, including wrapping, sampling or writing to another space, inherits the necessary bounds. |
| `no_nine` | At t = 1, F = 1 and ε = 0.01, at most eight individual membership questions can each be guaranteed correct for all subsets. |

For nine channels the required inequality would be 9 > 0.02 × 511 = 10.22. This fails regardless of the total number of channels. In a bank of 4,096 with those parameters at least 4,088 membership questions lack a worst-case guarantee. This does not say that 4,088 clocks are inactive or that eight are achievable. A reader can also learn something useful even if it cannot identify any particular clock under every possible input.

## Checks on the interpretation

- The lower bound holds for any bounded nonnegative rates. Distinct log primes supply eventual recovery by excluding exact subset collisions. Other noncolliding banks share that property.
- A fixed small question can remain fast. The theorem finds a hard bit, then bounds the number of easy ones. It does not make every bit hard.
- Errors are in unwrapped phase increments. If the sensor later wraps or samples them, the impossibility still holds. Eventual recovery may fail after that loss.
- With exact real-valued increments, no positive precision-based delay follows at ε = 0. With a sparse prior, separate channels, label-dependent initial phases or extra information about the input, the assumptions must be revisited.
- The model describes access to one relation through a specified channel. It does not equate the number of readable bits with the intrinsic dimension of the whole or derive a law of four-dimensional spacetime. The earlier simulations with selected pairs and random noise are different experiments.

Run from `lean/mathlib` with the pinned dependencies available.

```sh
lake build Unification.RobustRegistration
lake env lean Unification/RobustRegistration.lean
```
