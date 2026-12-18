import Unification.OscillatorNavierStokes.SolutionLimit

/-!
# Galerkin Navier–Stokes from a conservative oscillator whole

The capstone of `OscillatorNavierStokes`. Fix a Galerkin truncation `T`, a viscosity `ν ≥ 0` and a
time `t > 0`. The wholes are the concrete lattice wholes `viscousWhole T ν L n`
(`GalerkinWhole.galerkinWhole` with zero resolved frequencies, the triad advection on the resolved
modes, and for each wavevector `k` a lattice bath `Ωⱼ = jΔₙ`, `|j| ≤ Nₙ`, with couplings
`cₖⱼ = √(J_L(jΔₙ) Δₙ)` from the Gaussian band of coupling density `ν |k|²`, `DenseBath`).

`oscillator_navier_stokes` states, in one place:

1. *Exact law.* Along every solution with an initially empty bath, every resolved mode obeys
   exactly `dûₖ/dt = navierQuad(û, û)ₖ - ∫₀ᵗ Kₖ(t-s) ûₖ(s) ds`.
2. *Physical path and conservation.* A solution with an empty bath and solenoidal real initial
   field stays solenoidal and real, and resolved energy plus bath energy stays equal to the initial
   resolved energy.
3. *Markov limit of the vector field.* Along every continuous resolved path the exact memory term
   converges, first as the lattice becomes dense and then as the band becomes flat, to
   `ν |k|² ûₖ(t)`; the exact vector field converges to the Galerkin Navier–Stokes vector field.
4. *Energy bookkeeping.* In the Markov limit the bath gains energy at the rate at which the viscous
   term removes it from the resolved modes.
5. *Convergence of solutions.* Along a diagonal refinement `m`, solutions of the wholes
   `viscousWhole T ν L (m L)` from a solenoidal real initial field converge uniformly on `[0, t]`
   to the Galerkin Navier–Stokes solution from the same field, as `L → ∞`.

What is assumed: `γₖ = ν |k|²` is taken as the coupling density here (it is derived from
relational registration in `RelationalViscosity.relational_viscosity`). In part 5 the
existence of the solutions (of each finite whole for all times, and of Galerkin Navier–Stokes on
`[0, t]`) is a hypothesis; the uniform bound is proved. The diagonal `m` is shown to exist, not
computed. Nothing here concerns the continuum Navier–Stokes equations: `T` is finite.

`oscillator_navier_stokes_of_family` is the earlier form for any family of finite baths satisfying
`Viscosity.ViscousBathFamily`, with `PhysicalPath` as a hypothesis.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex Filter Set Unification.Triads
open scoped Topology ComplexConjugate

variable {T : Truncation}

/-- **Parts 1–4 for any family of finite baths satisfying `ViscousBathFamily`.** The exact law, exact
conservation along a `PhysicalPath`, the Markov limit of the memory term and of the vector field,
and the energy bookkeeping. -/
theorem oscillator_navier_stokes_of_family (ν : ℝ) {t : ℝ} (ht : 0 < t) {J : ℕ → Type*}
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

/-- The concrete conservative whole of width `L` and refinement `n`: zero resolved frequencies, the
triad advection, and the lattice baths of `DenseBath.viscousLattice_family`. -/
abbrev viscousWhole (T : Truncation) (ν L : ℝ) (n : ℕ) : Whole (Coord T) (LatticeIndex n) :=
  galerkinWhole T (fun _ => 0) (viscousLatticeΩ L n) (viscousLatticeC ν L n)

/-- **Galerkin Navier–Stokes is the Markov limit of the resolved shadow of a conservative
oscillator whole.** For `ν ≥ 0` and `t > 0`, with the concrete wholes `viscousWhole T ν L n`, all
five parts of the module docstring hold. No hypothesis remains on the baths or on the trajectory;
part 5 assumes only that the solutions exist. -/
theorem oscillator_navier_stokes {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    -- 1. the exact law of every finite whole with an empty bath
    (∀ L n (u : ℝ → Coord T → ℂ) (b : ℝ → Coord T → LatticeIndex n → ℂ),
      IsWholeSolution (viscousWhole T ν L n) u b → b 0 = 0 →
      ∀ k a s, HasDerivAt (fun r => u r (k, a))
        (navierQuad T (toField T (u s)) (toField T (u s)) k a -
          memory (viscousWhole T ν L n) u (k, a) s) s) ∧
    -- 2. the solenoidal real sector is invariant, and energy is conserved
    (∀ L n (u : ℝ → Coord T → ℂ) (b : ℝ → Coord T → LatticeIndex n → ℂ),
      IsWholeSolution (viscousWhole T ν L n) u b → b 0 = 0 →
      IsIncomp T (toField T (u 0)) → IsReal T (toField T (u 0)) →
      PhysicalPath u ∧ ∀ s, shadowEnergy (u s) + bathEnergy (b s) = shadowEnergy (u 0)) ∧
    -- 3. the Markov limit of the exact memory term and of the vector field
    (∀ (v : ℝ → Coord T → ℂ), (∀ p, Continuous fun s => v s p) → ∀ k a,
      (∀ L, 0 < L → Tendsto (fun n => memory (viscousWhole T ν L n) v (k, a) t) atTop
        (𝓝 (bandMemory ν L v (k, a) t))) ∧
      Tendsto (fun L => navierQuad T (toField T (v t)) (toField T (v t)) k a -
          bandMemory ν L v (k, a) t) atTop
        (𝓝 ((navierQuad T (toField T (v t)) (toField T (v t)) k +
          viscousTerm T ν (toField T (v t)) k) a))) ∧
    -- 4. bath gain equals viscous loss in the Markov limit
    (∀ (v : ℝ → Coord T → ℂ), (∀ p, Continuous fun s => v s p) →
      Tendsto (fun L => 2 * ∑ p, (conj (v t p) * bandMemory ν L v p t).re) atTop
        (𝓝 (-(2 * ∑ p, (conj (v t p) * viscousTerm T ν (toField T (v t)) p.1 p.2).re)))) ∧
    -- 5. solutions of the wholes converge to the Galerkin Navier–Stokes solution
    (∃ m : ℝ → ℕ, ∀ (x₀ : Coord T → ℂ), IsIncomp T (toField T x₀) → IsReal T (toField T x₀) →
      ∀ (u : ℝ → ℝ → Coord T → ℂ) (b : (L : ℝ) → ℝ → Coord T → LatticeIndex (m L) → ℂ)
        (v : ℝ → Coord T → ℂ),
      (∀ L, 0 < L → IsWholeSolution (viscousWhole T ν L (m L)) (u L) (b L)) →
      (∀ L, 0 < L → u L 0 = x₀ ∧ b L 0 = 0) →
      GalerkinNSSolution ν t v x₀ →
      TendstoUniformlyOn u v atTop (Icc 0 t)) := by
  obtain ⟨h1, -, h3, h4⟩ := oscillator_navier_stokes_of_family (T := T) ν ht
    (viscousLattice_family hν ht.le)
  refine ⟨h1, ?_, h3, h4, finite_wholes_tendsto_navier_stokes hν ht.le⟩
  intro L n u b h h0 hI hR
  have hp := physicalPath_of_empty_bath (viscousLattice_symmetric ν L n) h hI hR h0
  refine ⟨hp, fun s => ?_⟩
  rw [galerkin_energy_conserved h hp s, h0]
  simp [bathEnergy]

#print axioms oscillator_navier_stokes_of_family
#print axioms oscillator_navier_stokes

end Unification.OscillatorNavierStokes
