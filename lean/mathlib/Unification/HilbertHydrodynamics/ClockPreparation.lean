import Unification.HilbertHydrodynamics.ClockInjection
import Unification.HilbertHydrodynamics.ClockSines

/-!
# One signed quadrature of the log-prime clock

The variable s is the preparation time on the arithmetic orbit. After
preparation, detector time starts at zero. We use the positive ray only,
with weights fixed by the prime-power preparation. The real projection
is the negative imaginary component, so it retains a signed sine.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.PrimeOrbitStates OrbitSector PrimeFlow Filter
open scoped Topology

def primeBand (σ : ℝ) (h : 1 < σ) (s : ℝ) : Band :=
  sineChannel (evolve s (prepared σ h))

variable (σ : ℝ) (h : 1 < σ)

theorem primeBand_field (s : ℝ) :
    sineChannel (read (flow rate s (liftField (prepared σ h)))) = primeBand σ h s := by
  rw [read_flow, read_lift]
  rfl

theorem primeBand_energy (s : ℝ) :
    ‖primeBand σ h s‖ ^ 2 + ‖cosineChannel (evolve s (prepared σ h))‖ ^ 2 =
      ‖prepared σ h‖ ^ 2 := by
  rw [primeBand, split_energy, evolve_isometry]

theorem primeBand_at (s : ℝ) (n : ℕ) :
    primeBand σ h s n = Real.sin (s * Real.log n) * Real.sqrt (weight σ n) := by
  rw [primeBand, sineChannel, channel_at]
  change -((rotation s n * (Real.sqrt (weight σ n) : ℂ)).im) = _
  have hi (a : ℝ) : (Complex.exp ((a : ℂ) * Complex.I)).im = Real.sin a := by
    simp [Complex.exp_im]
  rw [rotation, Complex.mul_im, hi]
  simp

theorem primeBand_left (s : ℝ) (j : ℤ) (hj : j ≤ 0) :
    primeBand σ h s j = 0 := by
  rcases hj.eq_or_lt with rfl | hj
  · simpa using primeBand_at σ h s 0
  exact channel_negative _ _ hj

theorem primeBand_one (s : ℝ) : primeBand σ h s 1 = 0 := by
  simpa using primeBand_at σ h s 1

theorem primeBand_zero : primeBand σ h 0 = 0 := by
  apply lp.ext
  funext j
  change primeBand σ h 0 j = 0
  by_cases hj : j ≤ 0
  · exact primeBand_left σ h 0 j hj
  have eq := primeBand_at σ h 0 j.toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ j)] at eq
  simpa using eq

theorem primeBand_sine {s t : ℝ} (n : ℕ) (hn : n.Prime)
    (he : primeBand σ h s n = primeBand σ h t n) :
    Real.sin (s * Real.log n) = Real.sin (t * Real.log n) := by
  have hw : 0 < weight σ n := by
    rw [weight, ArithmeticFunction.vonMangoldt_apply_prime hn]
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn.one_lt
    exact div_pos (Real.log_pos h1) (Real.rpow_pos_of_pos (by linarith) _)
  rw [primeBand_at, primeBand_at] at he
  exact mul_right_cancel₀ (Real.sqrt_pos.mpr hw).ne' he

theorem primeBand_identifies {s t : ℝ}
    (h2 : primeBand σ h s 2 = primeBand σ h t 2)
    (h3 : primeBand σ h s 3 = primeBand σ h t 3)
    (h5 : primeBand σ h s 5 = primeBand σ h t 5) : s = t := by
  apply log_sine_three
  · simpa using primeBand_sine σ h 2 (by decide) (s := s) (t := t) h2
  · simpa using primeBand_sine σ h 3 (by decide) (s := s) (t := t) h3
  · simpa using primeBand_sine σ h 5 (by decide) (s := s) (t := t) h5

theorem primeBand_returns :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ s, Tendsto (fun n => primeBand σ h (τ n + s)) atTop (𝓝 (primeBand σ h s)) := by
  obtain ⟨τ,hτ,hr⟩ := simultaneous_return
  refine ⟨τ,hτ,fun s => ?_⟩
  simp only [primeBand, evolve_add]
  exact (sineChannel.continuous.tendsto _).comp (hr _)

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.primeBand_field
#print axioms HilbertSpine.ShearSector.primeBand_energy
#print axioms HilbertSpine.ShearSector.primeBand_at
#print axioms HilbertSpine.ShearSector.primeBand_left
#print axioms HilbertSpine.ShearSector.primeBand_one
#print axioms HilbertSpine.ShearSector.primeBand_zero
#print axioms HilbertSpine.ShearSector.primeBand_sine
#print axioms HilbertSpine.ShearSector.primeBand_identifies
#print axioms HilbertSpine.ShearSector.primeBand_returns
