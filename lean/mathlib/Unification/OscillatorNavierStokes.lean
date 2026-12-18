import Unification.OscillatorNavierStokes.Elimination
import Unification.OscillatorNavierStokes.GalerkinWhole
import Unification.OscillatorNavierStokes.MarkovLimit
import Unification.OscillatorNavierStokes.Viscosity
import Unification.OscillatorNavierStokes.DenseBath
import Unification.OscillatorNavierStokes.Reflection
import Unification.OscillatorNavierStokes.SolutionLimit
import Unification.OscillatorNavierStokes.PrimeArrow
import Unification.OscillatorNavierStokes.Derivation

/-!
# Navier–Stokes as the resolved shadow of a conservative oscillator whole

Galerkin Navier–Stokes on a truncation `T` is derived from a conservative whole: the resolved
Fourier modes with their triad advection, each coupled linearly to a bath of oscillators.

* `Elimination`: exact elimination of the bath; the generalized Langevin equation and the exact
  energy balance of resolved modes plus bath.
* `GalerkinWhole`: the triad advection `Triads.navierQuad` as the resolved nonlinearity; exact
  energy conservation; the prime orbit sector as a force-free part of the resolved sector.
* `MarkovLimit`: the memory term tends to local damping as the band becomes flat
  (Wigner–Weisskopf).
* `Viscosity`: with coupling density `ν |k|²` (a choice), the Markov limit of the resolved law is
  Galerkin Navier–Stokes, and the bath gains what viscosity removes.
* `DenseBath`: the Riemann-sum limit `DenseBathLimit` for lattice baths, and a concrete
  `ViscousBathFamily` (lattice `Ωⱼ = jΔ`, couplings `√(J_L(jΔ)Δ)`).
* `Reflection`: the solenoidal real sector is invariant for symmetric bath data (conjugate
  reflection and ODE uniqueness; the divergences solve a linear conservative whole).
* `SolutionLimit`: a weighted Grönwall bound; solutions of the memory law, and of the exact finite
  wholes along a diagonal refinement, converge to the Galerkin Navier–Stokes solution.
* `PrimeArrow`: with prime-rooted bath frequencies `log p`, the memory of every finite cut
  returns, while that of the infinite prime bath drops on average.
* `Derivation`: the capstone `oscillator_navier_stokes`.

See `docs/OSCILLATOR_NAVIER_STOKES.md`.
-/
