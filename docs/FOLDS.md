# The folds as clocks

Premises: [ONTOLOGY.md](ONTOLOGY.md), section "The folds". The registration core: [REGISTRATION_CORE.md](REGISTRATION_CORE.md). Lean: `Unification/Folds.lean` (the fold happens once for the whole and recurs in every finite cut) and `Unification/FoldClock.lean` (those facts as counts on the registration core).

Each statement below carries one of three labels. **THEOREM**: proved in Lean, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`. **READING**: what the theorem is taken to mean in the programme; not proved, and not an objection. **Hypothesis**: a named assumption that a theorem takes as input. This page uses no hypotheses: every theorem here is unconditional.

## The objects

The whole is all prime oscillators together, `primeFlow t`: phase `t · log p` on the circle of each prime `p`. The real `t ≥ 0` is a label along the history. It is not a time. The fold is total alignment: every phase zero.

A finite cut `s` reads the phases of the primes in `s` only (`cutReading s t`). Its fold is approximate: a **bump** `f ≥ 0` on the cut's phases, continuous, positive at alignment, weighs how close the cut is to its fold.

- `foldCount s f`: the cut's own count of its folds, `t ↦ ∫₀ᵗ f(cutReading s σ) dσ`, a `RegistrationCore.TickCount` along labels `t ≥ 0`.
- `wholeFoldCount`: the number of labels in `[0, t]` at which the whole is exactly folded.

## What is proved

| Statement | Lean | Status |
| --- | --- | --- |
| The cut's fold count advances, per unit label, at the long-run rate `∫ f(x restricted to s) d(Haar) x` | `foldCount_rate` | THEOREM |
| The rate is positive, so every finite cut's fold count is unending | `foldRate_pos`, `foldCount_unending` | THEOREM |
| What a finite cut reads of Haar measure on the whole is the product of the normalised circle measures | `map_proj_primeHaar` | THEOREM |
| If `f ≤ M` and `f` vanishes except where every coordinate is within `ε` of alignment, the rate is at most `M (ε/π)^|s|` | `foldRate_le` | THEOREM |
| If `f ≥ m` wherever every coordinate is within `ε ≤ π` of alignment, the rate is at least `m (ε/π)^|s|`. With the line above: the rate lies between two multiples of `(ε/π)^|s|` | `le_foldRate` | THEOREM |
| The whole's fold count is `1` at every label: it ends | `wholeFoldCount_eq_one`, `wholeFoldCount_ends` | THEOREM |
| No count shares a clock both with a finite cut's fold count and with the whole's | `fold_no_shared_clock` | THEOREM |
| No count shares a clock with every finite cut's fold count and the whole's | `fold_no_global_clock` | THEOREM |
| For every finite cut: the fold recurs after every label, the count is unending, the rate is at most `M (ε/π)^|s|`, and some combination of at least `q` of its primes takes label length at least `π 2^q / Σ log p` to leave the fold for the opposite phase (when the cut has at least `8q` primes). For the whole: folded at label `0` only, never after, and its count ends | `fold_durability` | THEOREM |
| The label-`τ` shift `x ↦ x + primeFlow τ` on the forward orbit `{primeFlow t : t ≥ 0}` is a `Metatime.InjectiveWhole`. For `τ > 0` it has an intrinsic forward arrow: the fold has no predecessor | `forwardShift`, `forwardShift_hasIntrinsicForwardArrow` | THEOREM |
| A state at label `t` has a predecessor under the label-`τ` shift exactly when `τ ≤ t` | `forwardShift_mem_range_iff` | THEOREM |
| The same shift on the whole torus (the closure of the forward orbit, `closure_forwardOrbit`) or on the two-sided orbit `{primeFlow t : t ∈ ℝ}` is a bijection and has no arrow | `torusShift_not_hasIntrinsicForwardArrow`, `orbitShift_not_hasIntrinsicForwardArrow` | THEOREM |
| States along the history are ordered by their labels, with no count: the order is antisymmetric and transitive, and the fold comes before every state of the forward orbit | `isBefore_antisymm`, `isBefore_trans`, `fold_isBefore` | THEOREM |

## In plain words

Every finite cut keeps a clock: the count of its own folds. That count never stops (THEOREM). Its long-run rate is fixed by Haar measure alone. A cut that folds only when all of its `|s|` primes are within `ε` of alignment ticks at most `(ε/π)^|s|` as often as a cut that counts everything (THEOREM), and a bump that is at least `m` on that box ticks at least `m (ε/π)^|s|` (THEOREM). So the rate of a fold of tolerance `ε < π` falls exponentially in the number of primes read, with base `ε/π`, from both sides.

The whole keeps a count too, and it reads one: the whole is folded at one label and never again (THEOREM). So the whole's count of its folds ends, every finite cut's count is unending, and by `RegistrationCore.no_shared_clock` no count shares a clock with a finite cut and with the whole (THEOREM). This is the cosmology's case of `no_global_clock`: there is no clock that the cuts and the whole all keep.

The order of states needs no count. `Folds.primeFlow_injective` gives each state one label, so the states are ordered; the fold is first. On the forward orbit the shift by any positive label loses nothing and has states with no predecessor, exactly the states at labels below the shift, the fold among them: this is `Metatime.InjectiveWhole.HasIntrinsicForwardArrow` (THEOREM). On the whole torus, or on the orbit extended to negative labels, the same shift is a bijection and has no arrow (THEOREM). What gives the arrow is the starting state: the fold.

**READING.** Each recurrence of the fold in a cut is an event of that cut, and the fold count is that cut's own time. A cut cannot tell its recurrences apart from the single fold of the whole beyond its tolerance: "long ago" is the fold of the whole, "still today" is its recurrence in every finite cut. The fold of a larger cut recurs exponentially more rarely; the limit of all primes does not recur. This is premise 4 of the folds in counts: the first fold is durable only for the whole.

**READING.** Metatime is the order without a count, given by the fold as first state (`forwardShift_hasIntrinsicForwardArrow`). The counts (`foldCount`) come after, one per cut.

## What is not shown

- The cut's count is a soft count: it weighs closeness to alignment by `f`. Exact alignment of two or more primes of a cut is also a single event (the argument of `Folds.primeFlow_eq_zero_iff` works for any two primes with irrational log-ratio; it is proved here only for the whole, through the primes 2 and 3).
- Two finite cuts' fold counts are not shown to share or not share a clock.
- Identifying the first fold with the origin of the cosmology is a proposal (ONTOLOGY.md), not a result.
