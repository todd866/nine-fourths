import Unification.OscillatorNavierStokes.Elimination
import Unification.OscillatorNavierStokes.GalerkinWhole
import Unification.OscillatorNavierStokes.MarkovLimit
import Unification.OscillatorNavierStokes.Viscosity
import Unification.OscillatorNavierStokes.DenseBath
import Unification.OscillatorNavierStokes.Reflection
import Unification.OscillatorNavierStokes.SolutionLimit
import Unification.OscillatorNavierStokes.RelationalViscosity
import Unification.OscillatorNavierStokes.PrimeArrow
import Unification.OscillatorNavierStokes.Derivation
import Unification.OscillatorNavierStokes.ReversibleHandover
import Unification.OscillatorNavierStokes.EnergyClock
import Unification.OscillatorNavierStokes.ChannelCount
import Unification.OscillatorNavierStokes.RegistrationClock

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
* `DenseBath`: the Riemann-sum limit `DenseBathLimit` for lattice baths, and a concrete
  `ViscousBathFamily` (lattice `Ωⱼ = jΔ`, couplings `√(J_L(jΔ)Δ)`).
* `Reflection`: the solenoidal real sector is invariant for symmetric bath data (conjugate
  reflection and ODE uniqueness; the divergences solve a linear conservative whole).
* `SolutionLimit`: a weighted Grönwall bound; solutions of the memory law, and of the exact finite
  wholes along a diagonal refinement, converge to the Galerkin Navier–Stokes solution.
* `PrimeArrow`: with prime-rooted bath frequencies `log p`, the memory of every finite cut
  returns, while that of the infinite prime bath drops on average.
* `Derivation`: the capstone `oscillator_navier_stokes`.
* `ReversibleHandover`: at finite bandwidth `L` a mode of frequency `Ω` is damped at the golden
  rule rate `γ e^{-(Ω/L)²}`. A Leray blowup pushes the viscous-scale frequency past every `L`
  before `T★`, so the Markov (Navier–Stokes) law fails there. The exact law is time-reversible.
  Capstone `classical_fails_before_blowup`.
* `EnergyClock`: obstruction. A clock that counts bath energy in fixed quanta has bounded
  registered time, so it cannot register a finite-energy singularity.
* `ChannelCount`: the channel clock (least total leak rate `Σ ν |k|²` of the channels that register
  a fraction `θ` of the ℓ¹ readout), with capacity and lattice-packing lower bounds; the
  fixed-threshold and fixed-truncation ceilings.
* `RegistrationClock`: the capstone `bath_channel_clock_global`. A Leray-type blowup has divergent
  channel registered time and is global in it, with no Premise P. See `docs/PREMISE_P.md`.

See `docs/OSCILLATOR_NAVIER_STOKES.md` and `docs/REVERSIBLE_HANDOVER.md`.
-/
