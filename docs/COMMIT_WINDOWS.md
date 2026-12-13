# How often can the prime bank make a reliable record?

The [phase memory](PHASE_MEMORY.md) can select the right sign at arbitrarily
weak positive input if preparation is exact. A physical observer with a
fixed error tolerance faces a different question. Can it still write both
signs, and retain the distinction against a bounded disturbance?

For the calibrated memory below, **every finite bank of at least two
distinct log-prime modes repeatedly offers two usable intervals around a
high alignment**. Every starting phase configuration works. As the number
of modes grows, the long-run fraction of usable labels is exponentially
small and gaps of any fixed length eventually occur. Reversing both the
phases and the direction of traversal preserves the opportunities.

## What the existing spine supplies

The comparison uses [main at 0a7a135](https://github.com/todd866/nine-fourths/tree/0a7a135ea41ba3380e1ce6755e564d26d0f49702).
Three earlier registration modules, ClockShadow, TimingEcho and PrimeTime,
are already there with identical source. The remaining registration
development is on this branch.

| Existing result | Question addressed here |
|---|---|
| [PrimeBathArrow](../lean/mathlib/Unification/PrimeBathArrow.lean) bounds worst-case waits for a return near complex amplitude 1. | Does the slowdown survive if a detector accepts alignment at **any** common phase, from arbitrary initial phases? |
| [PhaseSlipClock](../lean/mathlib/Unification/PhaseSlipClock.lean) analyzes an assumed phase equation, locking and slips. | Which signals can prepare a protected record without specifying a law of motion through the encounter? |
| [TimeFromReversibleWhole](../lean/mathlib/Unification/TimeFromReversibleWhole.lean) distinguishes the number of histories from merging by a particular update. PrimeBathArrow supplies a detector of exact alignment on the prime-2 section. | Does a detector accepting an interval of phases still force history collisions? Can the same detector feed two updates with different merging costs? |
| [AgencyClause](../lean/mathlib/Unification/AgencyClause.lean) separates reversible reachability, finite readout and the price of commitment. | Which part of a record's directionality follows from the detector, and which depends on how memory is reused? |

The [capstone](../lean/mathlib/Unification/Spine.lean) and registration
library are separate imports under [Unification](../lean/mathlib/Unification.lean).
This comparison does not discharge the capstone's [physical assumptions](../survey/SPINE_ENTRY_AUDIT.md).

## A tolerance that excludes arbitrarily weak signals

Let $P$ be a prime cutoff, $N=\pi(P)$ the number of primes up to it, and

$$
m(s)=\frac1N\sum_{p\le P,\ p\ \mathrm{prime}}
e^{i(\theta_p+s\log p)},\qquad q(s)=|m(s)|^2.
$$

The real label $s$ orders configurations along a specified line. No physical
duration, spatial separation or conversion from $s$ to elapsed time is given.
All densities below use length in this label. Traversing the line at a
different rate can change a measured time fraction.

For the two free unit phasors $x,y$ of the memory, the undriven energy is
$E_q=4-(1-q)^2+|x+y-(1+q)|^2$. A message sign $b=\pm1$ uses the interference
coupling $D_b=E_q-4gq\,b\Im x$ with $g>0$.

Take an energy tolerance $\delta>0$ in memory units. Call a label **ready**
when both messages pass the following test. Every valid state within
$\delta$ of the driven global minimum must give the requested sign and
satisfy $E_q+\delta<4$ upon disconnection at fixed phases. This uses the
same tolerance for preparation and subsequent disturbance. Minima exist.
An input below the separating ceiling cannot change sign along a connected
perturbation remaining below it, even with a moving control.

Two **necessary** conditions follow by testing the wrong undriven well
and the best possible undriven floor, respectively.

$$
\delta < 8gq,\qquad \delta < (1-q)^2.
$$

A **sufficient** pair of inequalities is

$$
\delta < 4gq\sqrt{1-((1+q)/2)^2},\qquad
4gq+\delta\le(1-q)^2.
$$

These bounds leave an undecided range. For the example $g=\delta=1/16$,

- $q\le 1/8$ cannot reliably select the sign.
- $15/32\le q\le 17/32$ guarantees a reliable write.
- $q\ge3/4$ cannot supply the required disturbance margin.

The previous exact-release theorem treats a precise global minimum and
zero disturbance margin. The present guarantee is stronger and uses
different thresholds.

## Two usable intervals and a gap

The phase flow has dense forward tails on the prime torus. A finite
subcover makes the wait to any nonempty open target uniform across initial
phases, for each fixed bank. Opposing half the signs attains power below
$1/8$. Agreement gives power 1. Alternating these two targets produces a
low, a high and another low within a bounded interval. Continuous power
crosses $1/2$ on each side. The amplitude varies by at most
$\log P\,|\Delta s|$, so each crossing has a ready interval of radius

$$
w=1/(64\log P).
$$

The entire two-interval configuration recurs inside every sufficiently
long label interval. This gives a strictly positive lower occupation
bound for each finite bank. Neither a monotone approach nor a unique
peak is assumed. The two intervals concern separately possible preparations.
They do not establish that one memory will follow its moving minimum.

## Why a phase reference makes a difference

A bank aligned around phase $\pi/2$ has zero real readout and maximum
power. A bound on visits near complex amplitude 1 does not control such
events. Instead, for any chosen phases the dense prime flow approximates
that entire finite phase vector by a fixed label shift. A second shift
approximates a quarter turn. The same error bound works at **every** label.
At least one of the two real projections has magnitude at least
$\sqrt{q_0/2}$ when power reaches $q_0$. Applying the existing
[real projection tail](../lean/mathlib/Unification/AlignmentRare.lean) to
both shifted intervals and taking the approximation error to zero yields

$$
\limsup_{T\to\infty}
\frac{|\{s\in[0,T]:q(s)\ge q_0\}|}{T}
\le 4e^{-Nq_0/2},\qquad q_0>0.
$$

The vertical bars denote Lebesgue length. The theorem permits every
initial phase vector. It requires neither independent samples along the
line nor a probability distribution over preparations. Applying the
necessary signal condition gives

$$
\overline d_{\rm ready}\le 4e^{-N\delta/(16g)},\qquad
\overline d_{\rm ready}\ge\rho>0\ \Longrightarrow\
\frac{\delta}{g}\le \frac{16\log(4/\rho)}{N}.
$$

The second relation is a necessary resolution requirement. Increasing the
gain may also impair protection. The first bound can exceed one at small
$N$ and does not imply monotonicity between successive bank sizes.

For $g=\delta=1/16$, if every interval of length $L$ starting at
a nonnegative label contains a ready label, then

$$
L\ge \frac{\sqrt{2}}{80\log P}\exp(N/25)
\qquad\text{when }4e^{-N/25}<1/2.
$$

The proof thickens each hit into a region of slightly lower power, then
counts the minimum length covered in consecutive blocks. For **any** fixed
positive $g,\delta,L$, sufficiently large banks have empty intervals of
length $L$ arbitrarily far along every preparation's line. This is a
worst-case wait result. It supplies neither a mean first passage time nor
a universal exponential clock law. Growing equal-weight cuts also differ
from a single fixed square-summable infinite preparation.

## Does either side of alignment define an arrow?

Reversing the label and negating the starting phases conjugates the
signal. The detector depends only on its power. More generally, the
availability at $a-t$ is exactly the availability at $t$ for the
preparation obtained by reflecting the phases at $a$. The detector
has no intrinsic preference between the two intervals.

The [intermediate prime clock comparison](PRIME_COPY_GEOMETRY.md)
bounds the tensor cost of copying a label already readable at two sites
close to alignment. Our question concerns the protection of a newly
prepared distinction. To compare the conditions, start aligned. When
$|s|\log P\le 1/8$, the amplitude movement bound gives
$|m(s)|\ge 7/8$ and hence $q\ge49/64>3/4$. The calibrated memory cannot
pass its retention test anywhere on this short arc. This is a direct
corollary of the two inequalities. No conversion of tensor cost to
energy or heat is implied.

## What the finite observer loses

Restrict the detector to the two primes 2 and 3. Sample the availability
of a reliable write once per complete revolution of mode 2, as in
PrimeBathArrow. This inserts a sampling convention. The binary observation
reports whether the memory can safely accept a message. It records
neither its content nor whether the message was actually written.

The aligned state reads false. Every positive integer stride of the
sampled rotation reaches a true reading, because the prime-3 phase
retains infinite additive order and the sufficient band contains an
open interval. Distinct backward translates of the aligned state have
different future records. Otherwise their shift difference would force
a constant false reading on a whole stride. A finite prefix separates
any finite number of these preparations. This proves the spine's
`RichHistory` condition using an interval of phases.

Any finite register ultimately maps some different possible histories
to the same memory. But the update itself can retain or discard the old
memory given the new observation $o$. At each step the existing measure takes
the **maximum** over observations of the base-two log ratio of the number
of compatible old memory states to the number remaining after the update.
It sums those maxima across steps. The maximizers need not come from a
single trajectory. For the same detector these counts are exact.

| One-bit rule | Sum of worst-case bits merged over $k+1$ updates |
|---|---:|
| Replace the previous bit by $o$ | $k$ |
| Replace it by its XOR with $o$ | 0 |

Why is the first count exact? If each new observation determined its
predecessor, a reversible whole with a binary observation would induce
a permutation of the two signs. Its period would divide two, contradicting
the stride result. A common new observation therefore has two possible
predecessors. Reversibility makes such a pair possible at every positive
step. The first update starts from a fixed bit. XOR remains invertible
given the observation.

These worst-case counts over possible preparations leave open the
Shannon entropy rate, heat dissipated on an actual history and the
number of successful commits. A physical heat conclusion needs a
specified implementation and thermodynamic assumptions. The older
history-overflow quantity diverges for both updates. The distinction
matters when assigning a clock to memory loss.

## How long can a reversible register report the latest sample?

The XOR example leaves open a practical question. Can a more ingenious
register keep reporting the current signal indefinitely without merging
old states? Allow hidden states inside the register. Allow even a different
decoder at every sample. Require that the new register alone determine the
latest observation across all allowed preparations at that step.

**With $M$ memory states, every block of $M$ samples must have a readout
failure or a possible merger.** The source must be reversible with finite
but unbounded counts of distinguishable histories, as proved above for the
prime detector. Here $M$ counts states, so a register with $b$ bits has
$M=2^b$. A merger means that for the same current observation, two possible
old memory states reach the same new state at that step.

### Why the limit holds

1. Let $p(n)$ count the possible length-$n$ observation words. If
   $p(n+1)=p(n)$, each prefix has a unique next symbol. Shifting the
   prefix and appending that symbol gives the next prefix. Iterating
   would fix the entire future, contradicting unbounded history counts.
   Hence $p(n)\ge n+1$. The proof uses only the counts of finite words.
2. If a block is readable and has no possible mergers, its final memory
   determines the last observation. Given that observation the old memory
   is unique on the reachable inputs. Work backwards to recover the block.
   The starting memory may depend on everything preceding the block.
3. The source evolution is onto, so all $p(n)$ words are still possible at
   any offset. The final memory must have at least $p(n)$ states. Setting
   $n=M$ gives the contradiction. The stronger test $p(n)>M$ can give a
   shorter deadline for a particular source.

This supplies the `PersistentMemoryMerges` premise of the
[spine's mobile sector](../lean/mathlib/Unification/Spine.lean) for
registers that always report the latest sample from a rich source.
For the two-prime signal, XOR must fail this readout test at least once
per pair of samples. That failure means two preparations with equal
registers and different latest observations. A device intended only to
report parity can still be perfectly adequate for its purpose.

### The bound is sharp

Consider an integer shifted by one, observed only for equality to zero.
There is one marker on the whole orbit. Every length-$n$ observation word
is blank or has a single marker in one of $n$ positions. This yields
$n+1$ possibilities even though the source has no repeated pulses.

For $M\ge2$, start in state 0. On a marker, swap states 0 and 1. On a
blank, keep 0 fixed and cycle states 1 through $M-1$. Both updates
are permutations. For the first $M-1$ samples, state 1 means a marker
has just arrived. At sample $M$, a marker that arrived on sample 1
and a fresh marker both give state 1. No decoder seeing only that state
and the sample number can distinguish them. The example proves optimality
over the general class. A particular prime detector may fail sooner.

### What advances, and under which assumptions?

Let $U$ denote the sum of per-step worst-case merged bits. For a register
which always passes the readout test, each block of $M$ samples contains
a compatible input set of size $r\le M$ that maps to at most $r-1$
states. Consequently for every nonnegative integer $j$,

$$
U(jM) \ge j\log_2\!\left(\frac{M}{M-1}\right).
$$

The bound holds for the sum of step maxima. It does not say that one
trajectory experiences each maximum. The
[thermal model](../lean/mathlib/Unification/TimeFromReversibleWhole.lean)
selects a maximizing observation at each step, prepares a uniform
distribution on the compatible memories, confines the output to the
update image and assumes the second law for the step process. **Only
under those assumptions** does the same lower bound multiplied by
$k_B T\ln 2$ apply to the sum of the selected experiments' heats.

[StorageVsDynamics](../lean/mathlib/Unification/StorageVsDynamics.lean)
separates the number of independent frequencies from storage capacity.
Here the bridge is a task imposed on the memory. Two prime modes already
suffice to force mergers under continuous reuse for latest-sample readout.
No claim about the number of active frequencies follows from a merger.

The proof assumes an ordered sequence of observations, a prepared
register and a specified direction of updating. It also applies when
the source is traversed in reverse and the experiment restarted. It
cannot select an absolute direction of time. Keeping the incoming
signal in an external archive or consulting another system changes the
memory budget. A mechanism that only reports occasional successful
writes needs a fresh history-growth argument for that sampled sequence.

### Independent finite check

[readable_memory.rs](../rust/src/bin/readable_memory.rs) enumerates every
deterministic binary-input update table for the single-marker source
with initial state 0. It computes the reachable states and tests
decodability and conditional injectivity independently at each step.

| States | Tables tested | Longest readable, lossless start | Permutation pairs attaining it |
|---:|---:|---:|---:|
| 2 | 16 | 1 | 2 |
| 3 | 729 | 2 | 10 |
| 4 | 65,536 | 3 | 66 |
| 5 | 9,765,625 | 4 | 888 |

## Numerical check

[commit_windows.rs](../rust/src/bin/commit_windows.rs) uses an independent
search. For a first angle $a\in[0,\pi]$, the minimum energy over the
second phasor is

$$
E_0=4-(1-q)^2+
(\sqrt{1+(1+q)^2-2(1+q)\cos a}-1)^2.
$$

For a positive input sign put $v=4gq\sin a$. The best driven energy is
the minimum of $E_0-v$. The least driven energy of a failing state is the
minimum over angles of the smaller of $E_0+v$ (wrong side) and
$\max(E_0,4-\delta)-v$ (insufficient headroom). The second phasor
continuously spans the required energy range. Sign reflection covers
the negative message.

The code compares these two minima with tolerance on 4,096 angular and
4,096 power intervals. It leaves cases near the cutoff unresolved, using
discretization allowances for angular variation and rounding the power
to the nearest grid point. Floating-point rounding is not certified.
For each bank the deterministic scan takes 131,072 samples at
$s=i/32$ from zero, with initial phases $2\pi\{j\sqrt{2}\}$ in ascending
prime order, starting with $j=0$. The sufficient band is a subset of
the ready estimate in this run.

| Modes | Samples in sufficient band | Estimated ready | Unresolved | Estimated blocked |
|---:|---:|---:|---:|---:|
| 2 | 5,212 | 39,239 | 3,711 | 88,122 |
| 4 | 4,713 | 61,396 | 7,482 | 62,194 |
| 8 | 1,018 | 35,937 | 7,417 | 87,718 |
| 16 | 16 | 8,692 | 4,437 | 117,943 |
| 32 | 0 | 525 | 541 | 130,006 |
| 64 | 0 | 0 | 9 | 131,063 |

The sampled fraction rises from two to four modes before falling.
The finite scan cannot verify asymptotic densities or exclude later
events. A separate run starting aligned on the prime-2 section observed
all four possible adjacent pairs among the classified samples.

## Proof and replay

All modules below are in
[Unification.RegistrationSpine](../lean/mathlib/Unification/RegistrationSpine/).
Import `Unification.RegistrationSpine.CommitUpdate` for the original prime chain or `Unification.RegistrationSpine.ReadableClock` for its reusable-memory extension.

| Result | Lean declarations |
|---|---|
| Translate arbitrary phases and bound movement | `PhaseBlind.offset`, `projections`, `movement` |
| Concentration without a preferred phase | `PowerTail.power_tail`, `PowerWait.wait_bound`, `gaps` |
| Selection and resistance to disturbance | `RobustCommit.realizable`, `required`, `sufficient`, `durable` |
| Uniform finite recurrence and paired intervals | `CommitWindow.excursions`, `CommitClock.paired` |
| Large-bank obstruction | `CommitClock.rare`, `exponential`, `no_uniform_clock` |
| Direction, lower density and tolerance | `CommitSymmetry.reflected`, `CommitResolution.positive`, `resolution` |
| Sampled two-mode observer | `CommitRotation.ready_multiple`, `CommitHistory.rich`, `overflow`, `CommitUpdate.same_history` |
| History growth and backward recovery | `HistoryGrowth.lower`, `ReadableMemory.recover`, `capacity`, `block`, `persistent` |
| Clock rate, conditional heat and prime readout | `ReadableClock.linear`, `heat`, `prime`, `parity_fails` |
| Optimal universal block length | `ReadableSharp.sharp` |

Use the [integrated Lean replay](REGISTRATION_SPINE.md#source-map-and-replay).
Run the independent checks from the repository root.

```sh
cargo test --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin commit_windows --bin readable_memory
cargo run --release --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin commit_windows
cargo run --release --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin readable_memory
```
