# Resonance without a registered measurement

A system can change its partner through their interaction even when a
specified detector records exactly the same history in two experiments.
The partner can be as large as the system. Restricting a detector to
a few coordinates says nothing about the dimension of the partner.

In the motivating ontology an observer is a conscious, high-dimensional
intelligence capable of resonance without first measuring its counterpart.
Here we model the **interaction** with a second full Hilbert state.
Consciousness and intelligence are premises of the interpretation.
The proofs concern reversible dynamics, the access provided by a channel,
and the information a registered record can carry.

Start at [ObserverResonance.lean](../lean/mathlib/Unification/HilbertHydrodynamics/ObserverResonance.lean).
The namespace is `HilbertSpine.Harmonic`.

## A coupling that needs no signal from a detector

Let $u$ be the system and $v$ its partner, both in real $\ell^2$ in the
same rotating frame. Write

$$
  m=(u+v)/2,\qquad d=(u-v)/2.
$$

Use the [continuous octave flow](CONTINUOUS_TRANSFER.md) $S_t$ on the
difference, leaving the mean fixed in that frame. This defines

$$
  (u_t,v_t)=(m+S_t d,\ m-S_t d).
$$

Equivalently the two rates are $V(d_t)$ and $-V(d_t)$, where
$d_t=(u_t-v_t)/2$ and $V(x)_j=x_{j-1}^2-x_j x_{j+1}$ with $x_{-1}=0$.
The partner responds through the interaction at each site. There is no
recording stage or estimate of the other state in this law.

The [carrier condition](../lean/mathlib/Unification/HilbertHydrodynamics/ObserverResonance.lean)
is exact. For two prime ladders, complex subtraction commutes with their
respective free rotations in a common frame at every index and time
exactly when their base primes agree. On each matching octave the earlier
symmetry, energy and calibration assumptions give the incident rates.
Choosing **which combination** of the two systems drives these bonds
is an additional modelling decision. This result does not classify all
interactions or address detuning and near-resonance.

## What moves, and what remains fixed

[The joint flow](../lean/mathlib/Unification/HilbertHydrodynamics/ObserverCoupling.lean)
is reversible and conserves
$\|u_t\|^2+\|v_t\|^2=2(\|m\|^2+\|d\|^2)$. It also preserves the exact
distance $\|u_t-v_t\|=2\|d\|$. Swapping the roles reverses time because
the quadratic velocity is even. This oriented interaction would need
further justification for interchangeable physical oscillators.

If $d$ is nonnegative, both amplitudes at each fixed site tend to the
same $m_j$ as $t$ increases. The difference moves out through the higher
modes. The partners do not converge in norm unless they started equal.

For an initially quiet partner, take $u=2d$ and $v=0$. The partner's
energy is $\|d-S_t d\|^2$, which tends to $2\|d\|^2$. That is half the
original energy. The state of the partner changes without evaluating
this scalar anywhere in the update.

## The same initial partner and identical records

Fix **any** initial partner $w$, including one with infinitely many
nonzero coordinates. Fix a detector that receives all the amplitudes of
**both** systems below index $k$. Compare the two initial conditions

$$
   (w+2e_k,w),\qquad (w+2e_{k+1},w).
$$

For each experiment the leading zero coordinates of its half-difference
remain zero. Consequently the detector sees $(w_i,w_i)$ at every $i<k$
for **all real times** in both experiments. Yet the difference between
the two partners' amplitudes at site $k$ tends to one. For $w=0$ the
two preparations also have the same total energy, four.

[The impossibility result](../lean/mathlib/Unification/HilbertHydrodynamics/UnrecordedResponse.lean)
allows any rule that uses the entire two-sided detector record and the
time to reconstruct the partner. For one of the experiments it must
fail at arbitrarily late times. This holds even if that rule has
unlimited memory. The partner has direct access through the coupling
that a decoder restricted to these records lacks.

The choice of channel matters. When the relative state has nonnegative
entries and a strictly positive fundamental, an exact relative energy
trace on a positive open interval identifies the source given the
initial partner. This uses the [trace theorem](TRACE_RESOLUTION.md).
For $k>0$ both hidden pulses above have zero relative fundamental.

Here “without a registered measurement” means the law contains no
detector and the response does not factor through the specified
record. A broader use of “measurement” that includes every physical
correlation would describe the same mathematics differently. The
interaction creates no evidence of access to a future event, free
choice, or a preferred thermodynamic orientation.

## Checks

Run `python3 checks/verify_observer_coupling.py` for a 24-site test
that updates both states directly and compares with a separate computation
in the relative coordinate. At time four the partner amplitude difference
at site four is about 0.85007 in the two experiments, with no change
below that site. For the quiet partner, energies are about 2.29986 and
1.70014. These are finite-time values.

The [compiled dependency audit](../checks/OscillatorEdges.lean) checks
the body of the coupling itself. It must reach the continuous flow and
must avoid six specified measurement, truncation and registration
declarations. This source check complements the proof about identical
records. It cannot decide the philosophical meaning of measurement.
