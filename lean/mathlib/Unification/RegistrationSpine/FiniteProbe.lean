import Unification.RegistrationSpine.PhaseBalance

/-!
# Exact finite tests of the local interval

Two quarter-turn settings isolate the odd part of each sensor response.
The three measured discrepancies determine the entire mixed error.
A generic finite setting, even on a boundary record, need not read zero.
-/
namespace Unification.RegistrationSpine.FiniteProbe
open RecordCone RecordTests Orientation SmallSignal PhaseBalance Real Jacobson
noncomputable section

/-- Reset to the same preparation for each run. -/
def probe (u : Axis) (q k : V) : ℝ :=
  (reading u q k k (π/2) + reading u q k k (-(π/2))) / π

theorem unit_mask (u : Axis) (q k : V) (h : ∀ i, k i = 0 ∨ k i = 1) :
    probe u q k = diagonal q k := by
  rw [probe,finite,finite,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  unfold diagonal tangent
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with z|z
  · simp [z]
  · simp only [z,mul_one,one_mul,cos_add,cos_neg,sin_neg,cos_pi_div_two,sin_pi_div_two]
    field_simp
    ring

theorem reference (u : Axis) (q : V) :
    probe u q (balanced 1) = -sin (q 0) := by
  rw [unit_mask,gain]
  intro i
  fin_cases i <;> norm_num [balanced]

theorem axis_probe (u : Axis) (q : V) (i : Fin 4) (hi : i ≠ 0) :
    probe u q (axis i 1) = diagonal q (axis i 1) := by
  apply unit_mask
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [axis,basisVec,Pi.single_apply] at *

theorem exact_iff (u : Axis) (q : V) :
    (∀ i : Fin 4, i ≠ 0 → probe u q (axis i 1) = 0) ↔
    ∀ x, diagonal q x = probe u q (balanced 1) * gap x := by
  rw [reference,← three_iff]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [axis_probe u q i hi]

/-- The tests measure exactly the coefficients of the discrepancy.
This conclusion holds for all phase assignments, including unbalanced ones. -/
theorem residual_identity (u : Axis) (q x y : V) :
    tangent q x y - probe u q (balanced 1) * mix x y =
      probe u q (axis 1 1) * (x 1*y 1) +
      probe u q (axis 2 1) * (x 2*y 2) +
      probe u q (axis 3 1) * (x 3*y 3) := by
  rw [reference,axis_probe u q 1 (by decide),axis_probe u q 2 (by decide),
    axis_probe u q 3 (by decide),test q 1 (by decide),test q 2 (by decide),
    test q 3 (by decide)]
  simp only [tangent,Fin.sum_univ_four,mix]
  ring

theorem error_bound (u : Axis) (q x : V) {ε : ℝ}
    (e : ∀ i : Fin 4, i ≠ 0 → |probe u q (axis i 1)| ≤ ε) :
    |diagonal q x - probe u q (balanced 1) * gap x| ≤
      ε * (x 1^2 + x 2^2 + x 3^2) := by
  have term (i : Fin 4) (hi : i ≠ 0) :
      |probe u q (axis i 1) * (x i*x i)| ≤ ε * x i^2 := by
    rw [← sq,abs_mul,abs_of_nonneg (sq_nonneg (x i))]
    exact mul_le_mul_of_nonneg_right (e i hi) (sq_nonneg _)
  rw [diagonal,show gap x = mix x x by simp [gap,mix,sq],residual_identity,
    mul_add ε,mul_add ε]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (term 1 (by decide)) (term 2 (by decide))))
    (term 3 (by decide)))

def prepared : V := ![-(π/2),π/2,π/2,π/2]
def boundary : V := ![5,3,4,0]

theorem prepared_star : Calibrated prepared := by
  intro i hi
  fin_cases i <;> norm_num [prepared] at *

/-- Exact falsifier of extrapolating the differential to arbitrary probes. -/
theorem finite_failure (u : Axis) :
    gap boundary = 0 ∧ diagonal prepared boundary = 0 ∧
    reading u prepared boundary boundary (π/2) = 4*π := by
  have z : gap boundary = 0 := by norm_num [gap,boundary]
  refine ⟨z, by rw [diagonal_gap prepared_star,z,mul_zero],?_⟩
  rw [finite,Fin.sum_univ_four]
  norm_num [boundary,prepared]
  rw [show -(π/2) + π/2 * 5 = 2*π by ring,
    show π/2 + π/2 * 3 = 2*π by ring,
    show π/2 + π/2 * 4 = π/2 + 2*π by ring]
  simp
  ring

end
end Unification.RegistrationSpine.FiniteProbe
#print axioms Unification.RegistrationSpine.FiniteProbe.unit_mask
#print axioms Unification.RegistrationSpine.FiniteProbe.reference
#print axioms Unification.RegistrationSpine.FiniteProbe.axis_probe
#print axioms Unification.RegistrationSpine.FiniteProbe.exact_iff
#print axioms Unification.RegistrationSpine.FiniteProbe.residual_identity
#print axioms Unification.RegistrationSpine.FiniteProbe.error_bound
#print axioms Unification.RegistrationSpine.FiniteProbe.prepared_star
#print axioms Unification.RegistrationSpine.FiniteProbe.finite_failure
