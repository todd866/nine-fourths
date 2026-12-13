import Unification.RegistrationSpine.LoopBounds

/-!
# Which reversible loops produce quadratic responses?

A displacement and an additive read of the current state are both
reversible for *any* sensor. The register difference is a finite
difference of that sensor. An affine sensor is sufficient for clean
loops, whereas a nonlinear one can violate the composition test.
-/
namespace Unification.RegistrationSpine.LoopModel
open RecordCone Loop LoopBounds Orientation Real
noncomputable section

def displace : Control V where
  act x z := (z.1 + x, z.2)
  zero := by intro z; simp
  merge := by intro x y z; exact Prod.ext (by dsimp; abel) rfl
  passive := by intros; rfl

def readout (g : V → V) : Control V where
  act y z := (z.1, z.2 + y ⬝ᵥ g z.1)
  zero := by intro z; simp
  merge := by intro x y z; simp [add_dotProduct]; abel
  passive := by intro x r z; simp [shift,add_right_comm]

theorem difference (g : V → V) (x y q : V) (m : ℝ) :
    run displace (readout g) x y (q,m) = (q, m + y ⬝ᵥ (g (q+x) - g q)) := by
  simp [run,displace,readout,neg_dotProduct,sub_eq_add_neg,add_assoc]

theorem linear_clean :
    Clean displace (readout id) (fun x y => y ⬝ᵥ x) := by
  rintro x y ⟨q,m⟩
  simp [difference,shift]

def nonlinear (q : V) : V := ![gap q,0,0,0]

theorem cubic (x : V) :
    (run displace (readout nonlinear) x x (0,0)).2 = x 0 * gap x := by
  simp [difference,nonlinear,dotProduct,Fin.sum_univ_four,gap]

theorem reversible_failure :
    ¬ Composition.Pairwise (fun x => (run displace (readout nonlinear) x x (0,0)).2) := by
  intro h
  have e := h (balanced 1) (balanced 1) (balanced 1)
  simp only [cubic] at e
  norm_num [gap,balanced] at e

/-- Each coordinate is an offset from the same reference. The signed
contrast uses two unsigned measurements per oscillator. -/
def sensor (u : Axis) (q : V) : V :=
  fun i => contrast (raw u (u.pole + q i))

theorem measured (u : Axis) (q : V) (i : Fin 4) :
    sensor u q i = cos (q i) := by
  simp [sensor,projection]

theorem periodic (u : Axis) (q : V) (n : Fin 4 → ℤ) :
    sensor u (fun i => q i + n i * (2*π)) = sensor u q := by
  funext i
  rw [measured,measured,cos_add_int_mul_two_pi]

theorem bounded (u : Axis) (y : V) :
    StepBound (readout (sensor u)) y (∑ i, |y i|) := by
  rintro ⟨q,m⟩
  simp only [readout,add_sub_cancel_left,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul,measured]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

/-- Uniform real readout would destroy every signal, even if we retain
unwrapped phase representatives. -/
theorem uniform_zero (u : Axis) {w : V → V → ℝ}
    (h : Clean displace (readout (sensor u)) w) (x y : V) : w x y = 0 :=
  bounded_zero 0 h (a := 0) (by intro z; simp [displace]) (bounded u y)

end
end Unification.RegistrationSpine.LoopModel
#print axioms Unification.RegistrationSpine.LoopModel.difference
#print axioms Unification.RegistrationSpine.LoopModel.linear_clean
#print axioms Unification.RegistrationSpine.LoopModel.cubic
#print axioms Unification.RegistrationSpine.LoopModel.reversible_failure
#print axioms Unification.RegistrationSpine.LoopModel.measured
#print axioms Unification.RegistrationSpine.LoopModel.periodic
#print axioms Unification.RegistrationSpine.LoopModel.bounded
#print axioms Unification.RegistrationSpine.LoopModel.uniform_zero
