import Unification.PrimeTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A reversible exchange of two lifted angles

The mean angle and total action stay fixed. The relative angle q and
the action transferred to the first port J form a canonical pair.
The Hamiltonian below describes this relative motion. The input
parameters A and B set the baseline actions of the two ports.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open Real

def relative (θ φ t : ℝ) : ℝ := (θ - φ) * cos t

def impulse (c θ φ t : ℝ) : ℝ := -c * (θ - φ) * sin t

def angle (θ φ t : ℝ) : ℝ := (θ + φ) / 2 + relative θ φ t / 2

def action (A c θ φ t : ℝ) : ℝ := A + impulse c θ φ t

def hamiltonian (c q J : ℝ) : ℝ := J ^ 2 / (2 * c) + c * q ^ 2 / 2

theorem relative_swap (θ φ t : ℝ) : relative φ θ t = -relative θ φ t := by
  unfold relative
  ring

theorem impulse_swap (c θ φ t : ℝ) : impulse c φ θ t = -impulse c θ φ t := by
  unfold impulse
  ring

theorem angle_sum (θ φ t : ℝ) : angle θ φ t + angle φ θ t = θ + φ := by
  unfold angle
  rw [relative_swap θ φ]
  ring

theorem angle_difference (θ φ t : ℝ) : angle θ φ t - angle φ θ t = relative θ φ t := by
  unfold angle
  rw [relative_swap θ φ]
  ring

theorem action_sum (A B c θ φ t : ℝ) :
    action A c θ φ t + action B c φ θ t = A + B := by
  unfold action
  rw [impulse_swap c θ φ]
  ring

theorem relative_deriv (c θ φ t : ℝ) (hc : 0 < c) :
    HasDerivAt (relative θ φ) (impulse c θ φ t / c) t := by
  refine ((hasDerivAt_cos t).const_mul (θ - φ)).congr_deriv ?_
  unfold impulse
  field_simp

theorem impulse_deriv (c θ φ t : ℝ) :
    HasDerivAt (impulse c θ φ) (-c * relative θ φ t) t := by
  refine ((hasDerivAt_sin t).const_mul (-c * (θ - φ))).congr_deriv ?_
  unfold relative
  ring

theorem angle_deriv (c θ φ t : ℝ) (hc : 0 < c) :
    HasDerivAt (angle θ φ) (impulse c θ φ t / (2 * c)) t := by
  refine (((relative_deriv c θ φ t hc).div_const 2).const_add ((θ + φ) / 2)).congr_deriv ?_
  field_simp

theorem action_deriv (A c θ φ t : ℝ) :
    HasDerivAt (action A c θ φ) (-c * relative θ φ t) t :=
  (impulse_deriv c θ φ t).const_add A

theorem pair_rates (A B c θ φ t : ℝ) (hc : 0 < c) :
    HasDerivAt (angle θ φ) (impulse c θ φ t / (2 * c)) t ∧
    HasDerivAt (angle φ θ) (-(impulse c θ φ t / (2 * c))) t ∧
    HasDerivAt (action A c θ φ) (-c * relative θ φ t) t ∧
    HasDerivAt (action B c φ θ) (c * relative θ φ t) t := by
  refine ⟨angle_deriv c θ φ t hc, ?_, action_deriv A c θ φ t, ?_⟩
  · simpa only [impulse_swap c θ φ, neg_div] using angle_deriv c φ θ t hc
  · simpa only [relative_swap θ φ, neg_mul_neg] using action_deriv B c φ θ t

theorem hamiltonian_q (c q J : ℝ) :
    HasDerivAt (fun r => hamiltonian c r J) (c * q) q := by
  refine (((((hasDerivAt_id' q).pow 2).const_mul c).div_const 2).const_add
    (J ^ 2 / (2 * c))).congr_deriv ?_
  ring

theorem hamiltonian_J (c q J : ℝ) :
    HasDerivAt (fun P => hamiltonian c q P) (J / c) J := by
  refine ((((hasDerivAt_id' J).pow 2).div_const (2 * c)).add_const
    (c * q ^ 2 / 2)).congr_deriv ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The time derivatives are the two signed partial derivatives of H. -/
theorem hamilton_equations (c θ φ t : ℝ) (hc : 0 < c) :
    HasDerivAt (relative θ φ)
      (deriv (fun P => hamiltonian c (relative θ φ t) P) (impulse c θ φ t)) t ∧
    HasDerivAt (impulse c θ φ)
      (-deriv (fun r => hamiltonian c r (impulse c θ φ t)) (relative θ φ t)) t := by
  rw [(hamiltonian_J _ _ _).deriv, (hamiltonian_q _ _ _).deriv, ← neg_mul]
  exact ⟨relative_deriv c θ φ t hc, impulse_deriv c θ φ t⟩

theorem conserved (c θ φ t : ℝ) (hc : 0 < c) :
    hamiltonian c (relative θ φ t) (impulse c θ φ t) = c * (θ - φ) ^ 2 / 2 := by
  calc
    _ = c * (θ - φ) ^ 2 / 2 * (sin t ^ 2 + cos t ^ 2) := by
      unfold hamiltonian relative impulse
      field_simp
    _ = _ := by rw [sin_sq_add_cos_sq, mul_one]

theorem angle_zero (θ φ : ℝ) : angle θ φ 0 = θ := by
  rw [angle, relative, cos_zero]
  ring

theorem angle_pi (θ φ : ℝ) : angle θ φ Real.pi = φ := by
  rw [angle, relative, cos_pi]
  ring

theorem action_zero (A c θ φ : ℝ) : action A c θ φ 0 = A := by
  simp [action, impulse]

theorem action_pi (A c θ φ : ℝ) : action A c θ φ Real.pi = A := by
  simp [action, impulse]

theorem angle_neg (θ φ t : ℝ) : angle θ φ (-t) = angle θ φ t := by
  simp [angle, relative]

theorem action_neg (A c θ φ t : ℝ) : action A c θ φ (-t) = 2 * A - action A c θ φ t := by
  unfold action impulse
  rw [sin_neg]
  ring

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.relative_swap
#print axioms Unification.PrimeTransport.Exchange.impulse_swap
#print axioms Unification.PrimeTransport.Exchange.angle_sum
#print axioms Unification.PrimeTransport.Exchange.angle_difference
#print axioms Unification.PrimeTransport.Exchange.action_sum
#print axioms Unification.PrimeTransport.Exchange.relative_deriv
#print axioms Unification.PrimeTransport.Exchange.impulse_deriv
#print axioms Unification.PrimeTransport.Exchange.angle_deriv
#print axioms Unification.PrimeTransport.Exchange.action_deriv
#print axioms Unification.PrimeTransport.Exchange.pair_rates
#print axioms Unification.PrimeTransport.Exchange.hamiltonian_q
#print axioms Unification.PrimeTransport.Exchange.hamiltonian_J
#print axioms Unification.PrimeTransport.Exchange.hamilton_equations
#print axioms Unification.PrimeTransport.Exchange.conserved
#print axioms Unification.PrimeTransport.Exchange.angle_zero
#print axioms Unification.PrimeTransport.Exchange.angle_pi
#print axioms Unification.PrimeTransport.Exchange.action_zero
#print axioms Unification.PrimeTransport.Exchange.action_pi
#print axioms Unification.PrimeTransport.Exchange.angle_neg
#print axioms Unification.PrimeTransport.Exchange.action_neg
