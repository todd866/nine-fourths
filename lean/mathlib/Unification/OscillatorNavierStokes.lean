import Unification.OscillatorNavierStokes.Elimination
import Unification.OscillatorNavierStokes.GalerkinWhole
import Unification.OscillatorNavierStokes.MarkovLimit
import Unification.OscillatorNavierStokes.Viscosity
import Unification.OscillatorNavierStokes.RelationalViscosity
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
* `Viscosity`: with coupling density `ν |k|²`, the Markov limit of the resolved law is Galerkin
  Navier–Stokes, and the bath gains what viscosity removes.
* `RelationalViscosity`: the density `ν |k|²` derived from registration channels that read only
  velocity differences, isotropically: `γₐ(k) = Σ_r c(r)(1 - cos k·(a r))/a²`, which is `0` at
  `k = 0`, within `a² C |k|⁴` of `ν |k|²` with `ν = Σ_r c(r)|r|²/6`, and equal to it as `a → 0`.
* `PrimeArrow`: with prime-rooted bath frequencies `log p`, the memory of every finite cut
  returns, while that of the infinite prime bath drops on average.
* `Derivation`: the capstone `oscillator_navier_stokes`.

See `docs/OSCILLATOR_NAVIER_STOKES.md`.
-/
