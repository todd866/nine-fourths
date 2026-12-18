import Unification.OscillatorNavierStokes.Viscosity

/-!
# Galerkin Navier–Stokes from a conservative oscillator whole

The capstone of `OscillatorNavierStokes`. Fix a Galerkin truncation `T` and a viscosity `ν`. Take
a family of finite Galerkin wholes (`GalerkinWhole.galerkinWhole`), indexed by a band width `L`
and a refinement `n`, with zero resolved frequencies, the triad advection on the resolved modes,
and isotropic baths whose kernels approximate Gaussian bands of coupling density `ν |k|²`
(`Viscosity.ViscousBathFamily`).

`oscillator_navier_stokes` states, in one place:

1. *Exact law.* Along every solution with an initially empty bath, every resolved mode obeys
   exactly `dûₖ/dt = navierQuad(û, û)ₖ - ∫₀ᵗ Kₖ(t-s) ûₖ(s) ds`.
2. *Conservation.* If the resolved field stays solenoidal and real, resolved energy plus bath
   energy is exactly constant.
3. *Markov limit.* Along every continuous resolved path, the exact memory term converges, first
   as the baths become dense and then as the bands become flat, to `ν |k|² ûₖ(t)`; so the exact
   vector field converges to the Galerkin Navier–Stokes vector field `navierQuad(û, û)ₖ - ν |k|² ûₖ`.
4. *Energy bookkeeping.* In the Markov limit the bath gains energy at the rate at which the viscous
   term removes it from the resolved modes.

What is assumed: `γₖ = ν |k|²` is taken as the coupling density here (it is derived from
relational registration in `RelationalViscosity.relational_viscosity`);
`ViscousBathFamily` is a hypothesis on the chosen finite baths; `PhysicalPath` is a hypothesis
on the trajectory. Convergence of solutions (rather than of the vector field along a path) is not
proved.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex Filter Unification.Triads
open scoped Topology ComplexConjugate

variable {T : Truncation}

/-- **Galerkin Navier–Stokes is the Markov limit of the resolved shadow of a conservative
oscillator whole.** See the module docstring for the four parts. -/
theorem oscillator_navier_stokes (ν : ℝ) {t : ℝ} (ht : 0 < t) {J : ℕ → Type*}
    [∀ n, Fintype (J n)] {Ω : ℝ → (n : ℕ) → T.K → J n → ℝ} {c : ℝ → (n : ℕ) → T.K → J n → ℂ}
    (hB : ViscousBathFamily ν t Ω c) :
    -- 1. the exact law of every finite whole with an empty bath
    (∀ L n (u : ℝ → Coord T → ℂ) (b : ℝ → Coord T → J n → ℂ),
      IsWholeSolution (galerkinWhole T (fun _ => 0) (Ω L n) (c L n)) u b → b 0 = 0 →
      ∀ k a s, HasDerivAt (fun r => u r (k, a))
        (navierQuad T (toField T (u s)) (toField T (u s)) k a -
          memory (galerkinWhole T (fun _ => 0) (Ω L n) (c L n)) u (k, a) s) s) ∧
    -- 2. exact conservation of resolved plus bath energy
    (∀ L n (u : ℝ → Coord T → ℂ) (b : ℝ → Coord T → J n → ℂ),
      IsWholeSolution (galerkinWhole T (fun _ => 0) (Ω L n) (c L n)) u b → PhysicalPath u →
      ∀ s, shadowEnergy (u s) + bathEnergy (b s) = shadowEnergy (u 0) + bathEnergy (b 0)) ∧
    -- 3. the Markov limit of the exact memory term and of the vector field
    (∀ (v : ℝ → Coord T → ℂ), (∀ p, Continuous fun s => v s p) → ∀ k a,
      (∀ L, 0 < L → Tendsto
        (fun n => memory (galerkinWhole T (fun _ => 0) (Ω L n) (c L n)) v (k, a) t) atTop
        (𝓝 (bandMemory ν L v (k, a) t))) ∧
      Tendsto (fun L => navierQuad T (toField T (v t)) (toField T (v t)) k a -
          bandMemory ν L v (k, a) t) atTop
        (𝓝 ((navierQuad T (toField T (v t)) (toField T (v t)) k +
          viscousTerm T ν (toField T (v t)) k) a))) ∧
    -- 4. bath gain equals viscous loss in the Markov limit
    (∀ (v : ℝ → Coord T → ℂ), (∀ p, Continuous fun s => v s p) →
      Tendsto (fun L => 2 * ∑ p, (conj (v t p) * bandMemory ν L v p t).re) atTop
        (𝓝 (-(2 * ∑ p, (conj (v t p) * viscousTerm T ν (toField T (v t)) p.1 p.2).re)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L n u b h h0 k a s
    refine (generalized_langevin_empty_bath h h0 (k, a) s).congr_deriv ?_
    change -I * ((0 : ℝ) : ℂ) * u s (k, a) +
        navierQuad T (toField T (u s)) (toField T (u s)) k a - _ = _
    simp
  · intro L n u b h hp s
    exact galerkin_energy_conserved h hp s
  · intro v hv k a
    exact ⟨(galerkin_whole_markov_limit ν ht hB (fun _ => 0) hv k a).1,
      navier_stokes_markov_limit ν hv k a ht⟩
  · intro v hv
    exact bath_gain_eq_viscous_loss ν hv ht

#print axioms oscillator_navier_stokes

end Unification.OscillatorNavierStokes
