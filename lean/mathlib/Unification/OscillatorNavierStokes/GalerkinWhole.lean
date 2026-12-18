import Unification.OscillatorNavierStokes.Elimination
import Unification.HilbertHydrodynamics.OrbitSector

/-!
# The Galerkin shadow of a conservative oscillator whole

The resolved sector is a Galerkin truncation `T` of the Fourier velocity field: a shadow
coordinate is a pair `(k, a)` of a retained wavevector `k ∈ T.K` and a velocity component
`a : Fin 3`. Its nonlinear self-interaction is the Leray-projected triad advection
`Triads.navierQuad`. The unresolved sector gives every coordinate `(k, a)` its own oscillators
`j : J`, with frequencies `Ω k j` and couplings `c k j` that depend on the wavevector only, so
the bath is isotropic (`galerkinWhole`).

## What is proved

* `galerkin_power_eq_triForm`: the work of the nonlinear term is the real part of the triad form
  `T(u, u, u)`.
* `galerkin_power_eq_zero`: on solenoidal real fields it is zero (`Triads.energy_conservation`).
* `galerkin_energy_conserved`: along a solution of the whole whose resolved field stays
  solenoidal and real (`PhysicalPath`), shadow energy plus bath energy is exactly constant.
* `galerkin_generalized_langevin`: the resolved Fourier modes obey exactly
  `dûₖ/dt = -i ωₖ ûₖ + navierQuad(û, û)ₖ - ∫₀ᵗ Kₖ(t-s) ûₖ(s) ds + ηₖ(t)`.
* `galerkin_bath_gain`: the bath gains exactly the energy the memory and noise terms take from
  the resolved modes.
* `prime_sector_force_free`, `sample_physical`, `prime_lift_physical`: the transverse prime
  orbit sector of `HilbertSpine.OrbitSector` sits inside the resolved sector as solenoidal real
  fields on which the triad term vanishes identically. At every point of that sector the resolved
  law of the whole reduces to its linear part; the sector's own frequencies are `log n`
  (`HilbertSpine.OrbitSector.ray_rate`). Nothing here says a trajectory stays in the sector.

## What is assumed here

`PhysicalPath` is a hypothesis on the trajectory in this file. `Reflection` proves it for symmetric
bath data (`Ω (-k) (σ j) = -Ω k j`, `c (-k) (σ j) = conj (c k j)` for an involution `σ`) from
solenoidal real initial data and an empty bath (`physicalPath_of_empty_bath`).
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex Unification.Triads
open scoped ComplexConjugate

variable (T : Truncation) {J : Type*} [Fintype J]

/-- A resolved coordinate: a retained wavevector and a velocity component. -/
abbrev Coord := T.K × Fin 3

/-- A resolved state as a truncated Fourier velocity field. -/
def toField (x : Coord T → ℂ) : ModeField T := fun k a => x (k, a)

/-- A truncated Fourier velocity field as a resolved state. -/
def ofField (u : ModeField T) : Coord T → ℂ := fun p => u p.1 p.2

@[simp] theorem toField_ofField (u : ModeField T) : toField T (ofField T u) = u := rfl

@[simp] theorem ofField_toField (x : Coord T → ℂ) : ofField T (toField T x) = x := rfl

/-- The conservative whole over the Galerkin truncation `T`: resolved frequencies `ω`, the triad
advection as nonlinear term, and an isotropic bath with frequencies `Ω` and couplings `c`. -/
def galerkinWhole (ω : T.K → ℝ) (Ω : T.K → J → ℝ) (c : T.K → J → ℂ) : Whole (Coord T) J where
  ω p := ω p.1
  Ω p := Ω p.1
  c p := c p.1
  F x := ofField T (navierQuad T (toField T x) (toField T x))

variable {T}

/-- The resolved field stays solenoidal and real at every time. A hypothesis on the trajectory;
`Reflection.physicalPath_of_empty_bath` derives it for symmetric baths. -/
structure PhysicalPath (u : ℝ → Coord T → ℂ) : Prop where
  /-- Incompressibility `k · ûₖ = 0` at every time. -/
  incomp : ∀ t, IsIncomp T (toField T (u t))
  /-- Reality `û₋ₖ = conj ûₖ` at every time. -/
  real : ∀ t, IsReal T (toField T (u t))

omit [Fintype J] in
/-- The work of the triad term is the real part of the triad form `T(u, u, u)`. -/
theorem galerkin_power_eq_triForm (ω : T.K → ℝ) (Ω : T.K → J → ℝ) (c : T.K → J → ℂ)
    (x : Coord T → ℂ) :
    power (galerkinWhole T ω Ω c) x = (triForm T (toField T x) (toField T x) (toField T x)).re := by
  rw [power, triForm, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cDot, Complex.re_sum]
  rfl

omit [Fintype J] in
/-- **The triad term does no work on solenoidal real fields.** -/
theorem galerkin_power_eq_zero (ω : T.K → ℝ) (Ω : T.K → J → ℝ) (c : T.K → J → ℂ)
    {x : Coord T → ℂ} (hI : IsIncomp T (toField T x)) (hR : IsReal T (toField T x)) :
    power (galerkinWhole T ω Ω c) x = 0 := by
  rw [galerkin_power_eq_triForm, energy_conservation T hI hI hR, Complex.zero_re]

/-- **Energy conservation of the Galerkin whole.** Along a solution whose resolved field stays
solenoidal and real, the energy of the resolved modes plus the energy of the bath is exactly
constant. -/
theorem galerkin_energy_conserved {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ}
    {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) (hp : PhysicalPath u) (t : ℝ) :
    shadowEnergy (u t) + bathEnergy (b t) = shadowEnergy (u 0) + bathEnergy (b 0) :=
  total_energy_conserved h (fun s => galerkin_power_eq_zero ω Ω c (hp.incomp s) (hp.real s)) t

/-- **The resolved Fourier modes obey a generalized Langevin equation, exactly.** For every
retained wavevector `k` and component `a`,
`dûₖₐ/dt = -i ωₖ ûₖₐ + navierQuad(û, û)ₖₐ - ∫₀ᵗ Kₖ(t-s) ûₖₐ(s) ds + ηₖₐ(t)`, where the memory
kernel `K(k,a)(τ) = Σⱼ |cₖⱼ|² e^{-iΩₖⱼ τ}` depends on the wavevector only. -/
theorem galerkin_generalized_langevin {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ}
    {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) (k : T.K) (a : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => u s (k, a))
      (-I * (ω k : ℂ) * u t (k, a) + navierQuad T (toField T (u t)) (toField T (u t)) k a -
        memory (galerkinWhole T ω Ω c) u (k, a) t +
        noise (galerkinWhole T ω Ω c) (b 0) (k, a) t) t :=
  generalized_langevin h (k, a) t

/-- The memory kernel of the Galerkin whole at coordinate `(k, a)` is
`Σⱼ |cₖⱼ|² e^{-iΩₖⱼ τ}`, the same for the three components of a mode. -/
theorem galerkin_memoryKernel (ω : T.K → ℝ) (Ω : T.K → J → ℝ) (c : T.K → J → ℂ)
    (k : T.K) (a : Fin 3) (τ : ℝ) :
    memoryKernel (galerkinWhole T ω Ω c) (k, a) τ =
      ∑ j, (normSq (c k j) : ℂ) * rot (Ω k j) τ := rfl

/-- **The bath gains what the resolved modes lose.** Along a solution of the Galerkin whole, the
bath energy grows at exactly `2 Σ Re(conj û · (memory - noise))`. -/
theorem galerkin_bath_gain {ω : T.K → ℝ} {Ω : T.K → J → ℝ} {c : T.K → J → ℂ}
    {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) (t : ℝ) :
    HasDerivAt (fun s => bathEnergy (b s))
      (2 * ∑ p, (conj (u t p) * (memory (galerkinWhole T ω Ω c) u p t -
        noise (galerkinWhole T ω Ω c) (b 0) p t)).re) t :=
  bath_gain_eq_shadow_exchange h t

/-! ## The prime orbit sector inside the resolved sector -/

open HilbertSpine HilbertSpine.OrbitSector HilbertSpine.PrimeFlow

/-- The sample on `T` of a solenoidal real field of the Hilbert sum is solenoidal and real. -/
theorem sample_physical {v : Field} (hv : physical v) :
    IsIncomp T (sample T v) ∧ IsReal T (sample T v) :=
  ⟨fun k => hv.1 k.1, fun k => hv.2 k.1⟩

/-- Every lift of a prime orbit state, rotated by the logarithmic prime flow for any time `s`,
samples to a solenoidal real resolved field. -/
theorem prime_lift_physical (s : ℝ) (x : Unification.PrimeOrbitStates.State) :
    IsIncomp T (sample T (flow rate s (liftField x))) ∧
      IsReal T (sample T (flow rate s (liftField x))) :=
  sample_physical (admissible (lift_physical x) s)

omit [Fintype J] in
/-- **The prime orbit sector is force-free.** On phase-rotated lifts of prime orbit states the
nonlinear term of the Galerkin whole vanishes identically: at every point of that sector the
resolved law reduces to its linear part. -/
theorem prime_sector_force_free (ω : T.K → ℝ) (Ω : T.K → J → ℝ) (c : T.K → J → ℂ)
    (ρ : Wave → ℝ) (s : ℝ) (x : Unification.PrimeOrbitStates.State) :
    (galerkinWhole T ω Ω c).F (ofField T (sample T (flow ρ s (liftField x)))) = 0 := by
  funext p
  change navierQuad T (sample T (flow ρ s (liftField x))) (sample T (flow ρ s (liftField x)))
    p.1 p.2 = 0
  rw [advection_zero T ρ ρ s s x x]
  rfl

#print axioms galerkin_power_eq_triForm
#print axioms galerkin_power_eq_zero
#print axioms galerkin_energy_conserved
#print axioms galerkin_generalized_langevin
#print axioms galerkin_bath_gain
#print axioms sample_physical
#print axioms prime_lift_physical
#print axioms prime_sector_force_free

end Unification.OscillatorNavierStokes
