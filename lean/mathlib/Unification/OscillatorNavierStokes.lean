import Unification.OscillatorNavierStokes.Elimination
import Unification.OscillatorNavierStokes.GalerkinWhole
import Unification.OscillatorNavierStokes.MarkovLimit
import Unification.OscillatorNavierStokes.Viscosity
import Unification.OscillatorNavierStokes.PrimeArrow
import Unification.OscillatorNavierStokes.Derivation
import Unification.OscillatorNavierStokes.ReversibleHandover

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
* `PrimeArrow`: with prime-rooted bath frequencies `log p`, the memory of every finite cut
  returns, while that of the infinite prime bath drops on average.
* `Derivation`: the capstone `oscillator_navier_stokes`.
* `ReversibleHandover`: at finite bandwidth `L` a mode of frequency `Ω` is damped at the golden
  rule rate `γ e^{-(Ω/L)²}`. A Leray blowup pushes the viscous-scale frequency past every `L`
  before `T★`, so the Markov (Navier–Stokes) law fails there. The exact law is time-reversible.
  Capstone `classical_fails_before_blowup`.

See `docs/OSCILLATOR_NAVIER_STOKES.md` and `docs/REVERSIBLE_HANDOVER.md`.
-/
