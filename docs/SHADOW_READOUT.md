# Can a fixed code reconstruct the moving state?

Take the [same Hilbert orbit](OSCILLATOR_SPINE.md), with nonnegative
initial amplitudes. At time $n$ the state is $u_n=T^n u$ in real
$\ell^2$. Suppose the observer has a **fixed continuous linear map**
$F$ to a finite-dimensional real normed space. A fixed decoder $D$
uses just the current code and is continuous at zero. It may be
nonlinear. The [error theorem](../lean/mathlib/Unification/HilbertHydrodynamics/ShadowReadout.lean)
gives

$$
 F(u_n)\longrightarrow 0,\qquad
 \|D(F(u_n))-u_n\|^2 \longrightarrow \|u\|^2 + \|D(0)\|^2.
$$

In particular a decoder with $D(0)=0$ asymptotically misses the entire
squared norm of a nonzero input. A nonzero default increases the limit.
The result is about the present state. The [boundary decoder](BOUNDARY_READOUT.md)
has a different task and information set. It uses an entire noiseless
future record to infer an **initial** state. A changing detector, memory
of earlier samples or a discontinuous decoder may require another analysis.

## Why this follows

1. Every continuous real linear functional is an inner product with
   some fixed vector. The orbit converges weakly to zero, so every such
   functional tends to zero on the orbit.
2. Apply that result to each coordinate of $F$. Finitely many coordinates
   suffice for convergence of the code in norm.
3. Continuity gives $D(F(u_n))\to D(0)$. The reverse triangle inequality
   shows that replacing the decoder output by $D(0)$ changes its distance
   to the moving state by a quantity tending to zero. Expand the squared
   distance to this fixed vector. The cross term vanishes by weak
   convergence, while the state norm is conserved.

## Which part of the physics program is connected?

The theorem `HilbertSpine.Harmonic.hinge_shadow_error` uses the actual
`code` field of [Hinge.IntelligentSystem](../lean/mathlib/Unification/Hinge.lean).
It specializes the state type to the existing real Hilbert space.
Continuity of that linear code is an **additional input**. It does not
follow from finite output dimension alone. The theorem applies the
code to the oscillator orbit. It supplies no equality between that
orbit and the system's fluid dynamics.

The scalar evaluation $u\mapsto u_0$ is a possible linear code. The
boundary energy $u_0^2$ is nonlinear and can be computed after that
evaluation. In particular $u$ and $-u$ give the same energy, whereas
the linear outputs have opposite signs. The finite memory update in
the oscillator example is an additional operation.

The [larger spine](../lean/mathlib/Unification/Spine.lean) still
requires independent physical premises. For example, the H1 conditions
specify an active three-dimensional Fourier triad and a record resolving
the Kolmogorov cell count. The thermal model specifies a bath and
write/reset cycles. The geometry uses a spacetime region, a measurer
field and a balance law. None of these data can be read off from the
squared error formula.

## Proof dependencies

The [dependency check](../checks/OscillatorEdges.lean) is an optional
leaf outside the proof library. After building the project, from
`lean/mathlib` run `lake env lean ../../checks/OscillatorEdges.lean`.
It uses the traversal in [the premise-map extractor](../lean/mathlib/scripts/premise_map.lean).
It starts from each compiled proof value and follows references in
project declarations and their types. These checks distinguish a
dependency from a file merely being imported. They do not establish
that every dependency is mathematically necessary.

The checks cover the return gap, memory equality, finite prediction,
prime calibration and shared orbit. They also verify that these proofs
do not invoke the agency module's Landauer or nonreturn results.
The latter includes an exact two-prime nonreturn statement. The
positive limiting distance on the coupled orbit is a separate result.
