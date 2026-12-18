import Unification.OscillatorNavierStokes.Viscosity

/-!
# Obstruction: a fixed-cost energy clock converges

A first candidate for the registration rate of the resolved shadow is the rate at which energy
leaves it for the bath, counted in quanta of a fixed size `ε₀ > 0`:

    w_E(t) = (rate of bath energy gain at t) / ε₀.

This is a Landauer-style clock: every tick costs the same energy `ε₀`. This module proves that it
cannot register a finite-time singularity of a finite-energy flow. Its registered time is the energy
the bath has gained, divided by `ε₀`. That is bounded by the conserved total energy.

## What is proved

* `energyClock_integral`: along every solution of a `Whole`, `∫₀ᵗ w_E = (B(t) − B(0)) / ε₀`, where
  `B` is the bath energy (the fundamental theorem of calculus applied to `bath_energy_hasDerivAt`).
* `energyClock_integral_le`: if the nonlinear term does no work (`total_energy_conserved`), then
  `∫₀ᵗ w_E ≤ (shadow energy + bath energy at 0) / ε₀` for every `t`.
* `energyClock_not_tendsto`: so `∫₀ᵗ w_E` does not tend to `+∞` along any nontrivial filter, in
  particular not as `t → T★⁻`.
* `galerkin_energyClock_not_tendsto`: the same for the Galerkin whole along a physical path.
* `navierStokes_energy_hasDerivAt`, `viscousClock_integral_le`, `viscousClock_not_tendsto`: the same
  for the Markov limit. Along a solenoidal real solution of Galerkin Navier–Stokes, the energy-cost
  clock `viscousLoss / ε₀` (the bath gain rate of `Viscosity.bath_gain_eq_viscous_loss`) integrates
  to `(E(0) − E(t)) / ε₀ ≤ E(0) / ε₀`.

## Reading

The continuum version of the last statement is Leray's energy inequality
`2 ν ∫₀ᵗ ‖∇u‖² ≤ ‖u₀‖²`, which every Leray–Hopf solution satisfies up to and through a singular time.
So a clock that counts energy quanta of fixed size registers only finitely many events before `T★`.
Divergent registered time cannot come from counting energy quanta. That is the negative result.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Complex Filter MeasureTheory intervalIntegral Unification.Triads
open scoped Topology ComplexConjugate

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- The rate `-2 exchangeRate` at which the bath gains energy from the shadow
(`bath_energy_hasDerivAt`). -/
def bathGainRate (W : Whole ι J) (x : ι → ℂ) (y : ι → J → ℂ) : ℝ := -(2 * exchangeRate W x y)

/-- The energy-cost clock: bath energy gain counted in quanta of size `ε₀`. -/
def energyClock (ε₀ : ℝ) (W : Whole ι J) (x : ι → ℂ) (y : ι → J → ℂ) : ℝ :=
  bathGainRate W x y / ε₀

omit [Fintype ι] in
theorem IsWholeSolution.continuous_bath {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (k : ι) (j : J) : Continuous fun s => b s k j :=
  continuous_iff_continuousAt.2 fun t => (h.bath t k j).continuousAt

theorem IsWholeSolution.continuous_bathGainRate {W : Whole ι J} {u : ℝ → ι → ℂ}
    {b : ℝ → ι → J → ℂ} (h : IsWholeSolution W u b) :
    Continuous fun s => bathGainRate W (u s) (b s) := by
  unfold bathGainRate exchangeRate
  refine (continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)).neg
  refine Complex.continuous_re.comp ((Complex.continuous_conj.comp (h.continuous_shadow k)).mul
    (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (h.continuous_bath k j))))

/-- **The energy clock counts bath energy.** Along every solution of the whole,
`∫₀ᵗ w_E = (B(t) − B(0)) / ε₀` with `B` the bath energy. -/
theorem energyClock_integral {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (ε₀ t : ℝ) :
    ∫ s in (0 : ℝ)..t, energyClock ε₀ W (u s) (b s) =
      (bathEnergy (b t) - bathEnergy (b 0)) / ε₀ := by
  unfold energyClock
  rw [intervalIntegral.integral_div]
  congr 1
  exact integral_eq_sub_of_hasDerivAt (fun s _ => bath_energy_hasDerivAt h s)
    (h.continuous_bathGainRate.intervalIntegrable 0 t)

/-- **Obstruction (A).** If the nonlinear term does no work, the registered time of the
energy-cost clock never exceeds the conserved total energy divided by `ε₀`. -/
theorem energyClock_integral_le {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (hF : ∀ t, power W (u t) = 0) {ε₀ : ℝ} (hε : 0 < ε₀) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, energyClock ε₀ W (u s) (b s) ≤
      (shadowEnergy (u 0) + bathEnergy (b 0)) / ε₀ := by
  rw [energyClock_integral h]
  refine div_le_div_of_nonneg_right ?_ hε.le
  have hc := total_energy_conserved h hF t
  have h1 : 0 ≤ shadowEnergy (u t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ bathEnergy (b 0) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- A function bounded above does not tend to `+∞` along a nontrivial filter. -/
theorem not_tendsto_atTop_of_le {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ} {C : ℝ}
    (h : ∀ t, f t ≤ C) : ¬ Tendsto f l atTop := fun ht =>
  (ht.eventually_gt_atTop C).exists.elim fun t ht' => (h t).not_gt ht'

/-- **The energy-cost clock does not diverge.** Under conservation, `∫₀ᵗ w_E` does not tend to
`+∞` along any nontrivial filter; in particular not as `t → T★⁻`. -/
theorem energyClock_not_tendsto {W : Whole ι J} {u : ℝ → ι → ℂ} {b : ℝ → ι → J → ℂ}
    (h : IsWholeSolution W u b) (hF : ∀ t, power W (u t) = 0) {ε₀ : ℝ} (hε : 0 < ε₀)
    (l : Filter ℝ) [l.NeBot] :
    ¬ Tendsto (fun t => ∫ s in (0 : ℝ)..t, energyClock ε₀ W (u s) (b s)) l atTop :=
  not_tendsto_atTop_of_le (energyClock_integral_le h hF hε)

/-- **The obstruction for the Galerkin whole.** Along a physical path of the Galerkin whole, the
energy-cost clock has bounded registered time and does not diverge as `t → T★⁻`. -/
theorem galerkin_energyClock_not_tendsto {T : Truncation} {ω : T.K → ℝ} {Ω : T.K → J → ℝ}
    {c : T.K → J → ℂ} {u : ℝ → Coord T → ℂ} {b : ℝ → Coord T → J → ℂ}
    (h : IsWholeSolution (galerkinWhole T ω Ω c) u b) (hp : PhysicalPath u) {ε₀ : ℝ}
    (hε : 0 < ε₀) (Tstar : ℝ) :
    ¬ Tendsto (fun t => ∫ s in (0 : ℝ)..t, energyClock ε₀ (galerkinWhole T ω Ω c) (u s) (b s))
      (𝓝[<] Tstar) atTop :=
  energyClock_not_tendsto h (fun s => galerkin_power_eq_zero ω Ω c (hp.incomp s) (hp.real s)) hε _

/-! ## The Markov limit: Galerkin Navier–Stokes -/

variable {T : Truncation}

/-- Along a solution of Galerkin Navier–Stokes that stays solenoidal and real, the energy
`Σ |ûₚ|²` decreases at exactly the viscous rate `viscousLoss`. -/
theorem navierStokes_energy_hasDerivAt (ν : ℝ) {x : ℝ → Coord T → ℂ}
    (hNS : ∀ s p, HasDerivAt (fun r => x r p)
      ((navierQuad T (toField T (x s)) (toField T (x s)) p.1 +
        viscousTerm T ν (toField T (x s)) p.1) p.2) s)
    (hp : PhysicalPath x) (s : ℝ) :
    HasDerivAt (fun r => shadowEnergy (x r)) (-viscousLoss ν (x s)) s := by
  unfold shadowEnergy
  refine (HasDerivAt.fun_sum fun p _ => hasDerivAt_normSq_complex (hNS s p)).congr_deriv ?_
  rw [← navier_stokes_energy_rate ν (hp.incomp s) (hp.real s), Finset.mul_sum]

theorem continuous_viscousLoss (ν : ℝ) {x : ℝ → Coord T → ℂ}
    (hx : ∀ p, Continuous fun s => x s p) : Continuous fun s => viscousLoss ν (x s) := by
  unfold viscousLoss
  exact continuous_const.mul (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((hx p).norm.pow 2))

/-- **Obstruction (A) in the Markov limit.** Along a solenoidal real solution of Galerkin
Navier–Stokes, the energy-cost clock `viscousLoss / ε₀` (the bath's gain rate in the Markov limit,
`bath_gain_eq_viscous_loss`) has registered time `(E(0) − E(t)) / ε₀ ≤ E(0) / ε₀`. -/
theorem viscousClock_integral_le (ν : ℝ) {x : ℝ → Coord T → ℂ}
    (hNS : ∀ s p, HasDerivAt (fun r => x r p)
      ((navierQuad T (toField T (x s)) (toField T (x s)) p.1 +
        viscousTerm T ν (toField T (x s)) p.1) p.2) s)
    (hp : PhysicalPath x) {ε₀ : ℝ} (hε : 0 < ε₀) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, viscousLoss ν (x s) / ε₀ =
        (shadowEnergy (x 0) - shadowEnergy (x t)) / ε₀ ∧
      ∫ s in (0 : ℝ)..t, viscousLoss ν (x s) / ε₀ ≤ shadowEnergy (x 0) / ε₀ := by
  have hx : ∀ p, Continuous fun s => x s p := fun p =>
    continuous_iff_continuousAt.2 fun s => (hNS s p).continuousAt
  have hint : ∫ s in (0 : ℝ)..t, viscousLoss ν (x s) / ε₀ =
      (shadowEnergy (x 0) - shadowEnergy (x t)) / ε₀ := by
    rw [intervalIntegral.integral_div]
    congr 1
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => navierStokes_energy_hasDerivAt ν hNS hp s)
      ((continuous_viscousLoss ν hx).neg.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg] at this
    linarith
  refine ⟨hint, ?_⟩
  rw [hint]
  refine div_le_div_of_nonneg_right ?_ hε.le
  have : 0 ≤ shadowEnergy (x t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **The viscous energy clock does not diverge.** -/
theorem viscousClock_not_tendsto (ν : ℝ) {x : ℝ → Coord T → ℂ}
    (hNS : ∀ s p, HasDerivAt (fun r => x r p)
      ((navierQuad T (toField T (x s)) (toField T (x s)) p.1 +
        viscousTerm T ν (toField T (x s)) p.1) p.2) s)
    (hp : PhysicalPath x) {ε₀ : ℝ} (hε : 0 < ε₀) (l : Filter ℝ) [l.NeBot] :
    ¬ Tendsto (fun t => ∫ s in (0 : ℝ)..t, viscousLoss ν (x s) / ε₀) l atTop :=
  not_tendsto_atTop_of_le fun t => (viscousClock_integral_le ν hNS hp hε t).2

#print axioms IsWholeSolution.continuous_bath
#print axioms IsWholeSolution.continuous_bathGainRate
#print axioms energyClock_integral
#print axioms energyClock_integral_le
#print axioms not_tendsto_atTop_of_le
#print axioms energyClock_not_tendsto
#print axioms galerkin_energyClock_not_tendsto
#print axioms navierStokes_energy_hasDerivAt
#print axioms continuous_viscousLoss
#print axioms viscousClock_integral_le
#print axioms viscousClock_not_tendsto

end Unification.OscillatorNavierStokes
