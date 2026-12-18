import Unification.PrimeMeanDimension
import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.PrimeFin

/-!
# A phase convention along each line of prime coordinates

Choose a bijection between integer sites with d channels and the primes.
This indexing is auxiliary. For a fixed time step, set the phase to one
at site zero and extend in both directions so that the rotation at each
site takes the next phase to the current one.
-/

noncomputable section
namespace Unification.PrimeTransport

open Unification.PrimeOrbitStates

def slots (d : ℕ) [NeZero d] : (ℤ × Fin d) ≃ Nat.Primes :=
  Classical.choice nonempty_equiv_of_countable

theorem prepared_prime_ne_zero (σ : ℝ) (h : 1 < σ) (p : Nat.Primes) :
    prepared σ h p.val ≠ 0 := by
  change (Real.sqrt (weight σ p.val) : ℂ) ≠ 0
  apply Complex.ofReal_ne_zero.mpr
  apply (Real.sqrt_pos.mpr _).ne'
  rw [weight, ArithmeticFunction.vonMangoldt_apply_prime p.property]
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  exact div_pos (Real.log_pos hp) (Real.rpow_pos_of_pos (zero_lt_one.trans hp) _)

variable {d : ℕ} [NeZero d]

def gauge (a : ℝ) (j : ℤ) (i : Fin d) : ℂ :=
  Int.inductionOn' (motive := fun _ => ℂ) j 0 1
    (fun k _ z => (rotation a (slots d (k, i)).val)⁻¹ * z)
    (fun k _ z => rotation a (slots d (k-1, i)).val * z)

theorem gauge_origin (a : ℝ) (i : Fin d) : gauge a 0 i = 1 := by
  unfold gauge
  rw [Int.inductionOn'_self]

theorem gauge_step (a : ℝ) (j : ℤ) (i : Fin d) :
    gauge a j i = rotation a (slots d (j, i)).val * gauge a (j+1) i := by
  by_cases hj : 0 ≤ j
  · have hr : rotation a (slots d (j, i)).val ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [rotation_unit]; exact one_ne_zero)
    unfold gauge
    rw [Int.inductionOn'_add_one hj, mul_inv_cancel_left₀ hr]
  · have h : j+1 ≤ 0 := by omega
    have he : gauge a (j+1-1) i =
        rotation a (slots d (j+1-1, i)).val * gauge a (j+1) i := by
      unfold gauge
      rw [Int.inductionOn'_sub_one h]
    simpa only [add_sub_cancel_right] using he

theorem gauge_unit (a : ℝ) (j : ℤ) (i : Fin d) : ‖gauge a j i‖ = 1 := by
  induction j using Int.inductionOn' with
  | b => exact 0
  | zero => rw [gauge_origin, norm_one]
  | succ j _ ih =>
    rw [gauge_step a j i, norm_mul, rotation_unit, one_mul] at ih
    exact ih
  | pred j _ ih =>
    rw [gauge_step a (j-1) i, norm_mul, rotation_unit, one_mul, sub_add_cancel]
    exact ih

end Unification.PrimeTransport

#print axioms Unification.PrimeTransport.prepared_prime_ne_zero
#print axioms Unification.PrimeTransport.gauge_origin
#print axioms Unification.PrimeTransport.gauge_step
#print axioms Unification.PrimeTransport.gauge_unit
