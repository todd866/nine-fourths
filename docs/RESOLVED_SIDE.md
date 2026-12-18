# What matrix multiplication can we recover from a turbulent record?

The [submitted BioSystems companion](https://github.com/todd866/nine-fourths/tree/biosystems-submitted-2026-12-05/lean/pulse)
distinguishes two counts. The Kolmogorov estimate counts resolution cells.
Matrix rank counts the separated products needed for a bilinear map.
This page tracks the work **after submission** on the proposed connection.

## What the proof now gives

Take a finite periodic three-dimensional Fourier cube of radius $K$.
The inputs are two real, divergence-free velocity fields, represented by
Hermitian Fourier tables. The output is the Leray projection of the
divergence of their symmetric flux. Write $V_K$ for that map.

Let $m(K)$ be the largest matrix side recoverable by two real linear
encoders, one application of $V_K$, and one real linear decoder. All
three linear maps may mix modes. Recovery must be exact on **all** matrix
inputs. Given any fixed $c>0$, the companion proves

$$
K(R)=\lfloor cR^{3/4}\rfloor,\qquad
\lim_{R\to\infty}\frac{\log m(K(R))}{\log R}=1.
$$

Here $R$ is the Reynolds parameter in the chosen cutoff. The proof does
not derive the cutoff from a flow. It determines a logarithmic growth
rate. For example, dividing $R$ by $\log R$ preserves this rate while
losing every fixed positive fraction of $R$ at large $R$.

| Step | Where to check it | What enters |
|---|---|---|
| Define exact recovery | [RecordRank](../lean/mathlib/Whole/RecordRank.lean), `RecordRestriction` | Arbitrary real linear maps on all three legs |
| Compare the vertex to independent products | [RecordMatch](../lean/mathlib/Whole/RecordMatch.lean), `record_finite_bounds` | Explicit Fourier encoders, a curl readout and the upper sampling scheme |
| Convert rank into a matrix side | [RecordMatch](../lean/mathlib/Whole/RecordMatch.lean), `record_rank_sandwich` and `record_side_nine_fourths` | K41 resolution and the real rank exponent |
| Supply the exponent | [Discharge](../lean/omega-bridge/OmegaBridge/Discharge.lean), `tendsto_log_recordMatrixRank_div_log` | The pinned [OpenAI proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean) |
| Check the composition | [ResolvedSide](../lean/omega-bridge/ResolvedSide.lean), `resolved_side_exponent` | The two rank definitions agree by reduction in one Lean 4.34.1 environment |

The [Zeitlin reduction](../lean/mathlib/Whole/ZeitlinHardness.lean)
concerns a separate two-dimensional matrix fluid. The three-dimensional
argument above uses a direct Fourier construction. Its two-input law
also differs from the [single-input update](../lean/mathlib/Whole/SelfUpdateRecorder.lean),
where conclusions about reachable data need their own premises.

## How much structure did the encoders supply?

**An independent product bank passes the same test.** Write $D_d$ for
$d$ parallel scalar multiplications. With $A\preceq B$ meaning that $A$
can be recovered from $B$, the finite comparison is

$$
D_{q(K)}\preceq V_K\preceq D_{6(3K+1)^3},\qquad
q(K)\ge K^3/8\quad(K\ge2).
$$

Given an algorithm with $d\le q(K)$ products, its input and output maps
can do the work of arranging the matrix indices. This explains why a
recovered product alone is weak evidence for the organization of a flow.

[RecordEndpoint](../lean/mathlib/Whole/RecordEndpoint.lean) proves an
exact criterion for a stronger claim. These three statements are equivalent,
with constants allowed to differ.

* Every positive integer side $n$ is recoverable from some $V_K$ with
  $(K+1)^4\le C n^3$ for one fixed $C$.
* The same holds with $D_{q(K)}$ in place of $V_K$.
* Ordinary real matrix rank satisfies $\operatorname{rank}(T_n)^4\le C' n^9$
  for all $n\ge1$.

The theorem proves the **equivalence**. The logarithmic limit alone
does not prove this uniform upper bound. Neither criterion requires a
trajectory to visit the encoded states.

## What if a detector reads a single Fourier mode?

In a narrower model each matrix pair on each leg has one wavevector in
$[-K,K]^3$. Every intended cycle closes. Each label can also carry a
power of a parameter tending to zero. The intended weights sum to zero,
and every unwanted closed coefficient that is nonzero must have positive
total weight to disappear. These are hypotheses on a proposed construction.

[WaveCollisions](../lean/mathlib/Whole/WaveCollisions.lean) proves that if
$Z$ counts closed off-cycle **label triples** with zero coefficient before
weighting, then

$$
n^6\le (3K+1)^3(n^3+2Z).
$$

In particular, when wavevector closure is the only selector, $n\le3K+1$.
At a K41 cutoff that allows at most order $R^{3/4}$. To reach a larger
side one must account for the zeros or change the encoding. Arbitrary
superpositions of modes are outside this obstruction. The
[ordered-advection calculation](SINGLE_WAVE.md) explains the role of
polarization zeros and why symmetric interactions require a separate test.

## What does a common detector reference buy?

The [detector model](../lean/mathlib/Unification/DetectorReference.lean)
keeps the state of each individual separate from the scalar reading.
The reference uses only those readings. Internal state spaces may differ.
This model begins when readings are available.

Suppose the detectors estimate a common signal. Assign the error
combination $z$ quadratic loss $\sum_i a_i z_i^2$ with $a_i>0$.
For centered, mutually uncorrelated errors of variances $a_i$ this is the
variance of the combination. Lean works with that deterministic quadratic
form. The statistical assumptions are inputs to its interpretation.

The difference of two distinct readings has loss $a_i+a_j$.
Among linear estimates preserving the signal, the unique minimum-loss
reference weights each reading in proportion to $1/a_i$.
Its loss is $H=(\sum_i 1/a_i)^{-1}$. Subtracting this reference from
reading $i$ leaves error with loss $a_i-H$. A relative reading also
removes the common signal. Recovering absolute values needs access to
the reference.

Let $f_i\in[0,1]$ be the scheduled fraction of trials on which detector
$i$ writes a relative reading. Otherwise it writes its raw reading.
With the reference available as side information, the total loss is

$$
\sum_i a_i - H\sum_i f_i.
$$

For three unit arms the pair losses stay fixed at 2.

| Recording rule | Total loss | Sum of pair losses divided by total loss |
|---|---:|---:|
| All raw | 3 | 2 |
| One relative reading per trial on average | 8/3 | 9/4 |
| All relative | 2 | 3 |

The middle protocol recovers the [tripod benchmark](../lean/mathlib/Unification/TripodElectrical.lean)
exactly. The two controls show why the recording rule matters.
A single estimate can be used by several detectors. The existence of one
reference does not imply that it is used once. These are squared-error
ratios. They are not bounds on matrix rank, measurements of heat or the
cost of generating the reference.

The same three detectors can also keep one raw reading and two relative
ones. Their total loss is then $7/3$. Both this protocol and the $8/3$
protocol allow **exact recovery of all three original readings**.
They differ in squared error despite carrying the same recoverable data.
This is an algebraic claim, without a bound on sensitivity to rounding.

More generally, if every arm sends a difference from the same reference,
the vector determines the raw readings up to a common shift. That shift is
the entire ambiguity. Any one absolute reading removes it, because all
the reference weights are positive. For a fixed set of relative arms
this is `encode_injective_iff`.

### Applying the detector rule to the reversible oscillator

The [joint check](../checks/ObserverReference.lean) combines the detector
rule with the [two-system experiment](https://github.com/todd866/nine-fourths/pull/154).
Two initial excitations have identical histories on every coordinate
below $k$. Now let the detectors measure coordinate $k$ itself. Every
detector gets the partner amplitude plus its own arbitrary offset, with
the same offset history in both experiments.

The difference between the two references tends to one. Yet all the
relative readings agree exactly at every time. The response has reached
the detectors and the choice of reference has erased it from the
transmitted record. Any detector keeping its absolute reading has a
contrast tending to one. This distinguishes never sampling a coordinate
from sampling it and losing the common signal.

## What would connect the physical claims?

The remaining questions are which encodings a flow can realize and why
a physical registrar would perform the minimal number of writes.
A useful test must constrain the allowed input and output maps using
observed dynamics, then check whether the independent-product control
still passes. A theory that uses the detector calculation also needs to
justify the reference protocol and connect its loss to a resource
monotone under the allowed operations.

[TripodRecord](../lean/mathlib/Unification/TripodRecord.lean) compares
the flat and branching prices. In the [upstream argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/intro.tex#L143-L201)
the critical tripod is part of a contradiction argument. The three
pairwise distances alone do not force the three-way price. A tensor
index is placed at a site, and identifying that site with an individual
or a detector is a modeling choice. The [prime-clock copy bound](PRIME_COPY_GEOMETRY.md)
begins with an already readable label.

The [prime orbit calculation](PRIME_ORBIT_READOUT.md) illustrates the same
distinction between a measured quantity and the parameter used to analyze it.

## Reproduce the checks

The main Lean 4.36.0 project imports the finite criterion, the collision
bounds and the detector calculation. Its normal verification command is
`(cd lean/mathlib && ./verify.sh)`.

For the direct matrix-rank link, first build the
[upstream dependencies](../lean/omega-bridge/README.md) at one of the
two revisions accepted by the [runner](../lean/omega-bridge/check_resolved.py).
From this repository run

```sh
python3 lean/omega-bridge/check_resolved.py /path/to/openai-math
```

The runner compiles four actual Whole modules, three companion modules
and the connecting theorem in a temporary directory using the upstream
toolchain. It checks both final axiom reports. It uses prebuilt upstream
objects and does not rebuild the OpenAI development from source.

The joint check is optional and also needs the oscillator modules from
[the observer branch](https://github.com/todd866/nine-fourths/tree/73bd3226751878cf2a0c677f50bf6e7096e69cc6).
In a checkout containing both sets of modules run

```sh
(cd lean/mathlib && lake build Unification.DetectorReference Unification.HilbertHydrodynamics.UnrecordedResponse && lake env lean ../../checks/ObserverReference.lean)
```

Before the branches land together, the same check can be run in a fresh
temporary directory from the repository root with the observer commit
available locally.

```sh
work=$(mktemp -d)
git archive 73bd3226751878cf2a0c677f50bf6e7096e69cc6 lean/mathlib | tar -x -C "$work"
cp lean/mathlib/Unification/{TripodElectrical,DetectorReference}.lean "$work/lean/mathlib/Unification/"
cp checks/ObserverReference.lean "$work/"
(cd "$work/lean/mathlib" && lake build Unification.DetectorReference Unification.HilbertHydrodynamics.UnrecordedResponse && lake env lean ../../ObserverReference.lean)
```
