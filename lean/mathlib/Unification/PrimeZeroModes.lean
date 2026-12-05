import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The term indexed by a zero ρ in the explicit formula for ψ has the form
`x^ρ / ρ`, up to sign and multiplicity. Here we evaluate one mode at a time.
The primes in a finite Euler product carry a different set of frequencies, log p. -/

namespace Unification.PrimeZeroModes

/-- Exactly the zeros covered by Mathlib's statement of RH. -/
def NontrivialZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1

/-- A necessary and sufficient spectral reading of RH. -/
def SquareRootModes : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ ρ‖ = Real.sqrt x

/-- Every zero wave has square-root amplitude precisely when RH holds.
For the reverse implication it suffices to observe the amplitude at x = exp 1. -/
theorem rh_iff_squareRootModes : RiemannHypothesis ↔ SquareRootModes := by
  constructor
  · intro h ρ hρ x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, h ρ hρ.1 hρ.2.1 hρ.2.2, Real.sqrt_eq_rpow]
  · intro h ρ hz htriv hone
    have he := h ρ ⟨hz, htriv, hone⟩ (Real.exp 1) (Real.exp_pos 1)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos 1), Real.sqrt_eq_rpow,
      Real.exp_one_rpow, Real.exp_one_rpow] at he
    exact Real.exp_injective he

/-- The zero's coefficient in the explicit formula contributes the factor 1 / ‖ρ‖. -/
theorem weighted_zero_mode_norm (h : SquareRootModes) {ρ : ℂ} (hρ : NontrivialZero ρ)
    {x : ℝ} (hx : 0 < x) : ‖(x : ℂ) ^ ρ / ρ‖ = Real.sqrt x / ‖ρ‖ := by
  rw [norm_div, h ρ hρ x hx]

end Unification.PrimeZeroModes

#print axioms Unification.PrimeZeroModes.rh_iff_squareRootModes
#print axioms Unification.PrimeZeroModes.weighted_zero_mode_norm
