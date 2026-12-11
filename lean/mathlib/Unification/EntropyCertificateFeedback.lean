import Unification.EntropyCertificate
import Unification.FeedbackBound

/-!
# Conditional entropy of a count table

Normalization requires positive total mass. For `u > 0`, joint entropy minus row
entropy is at least `(r : ℝ) / u` bits exactly when the integer certificate holds.
-/

namespace Unification.EntropyCertificate

open Landauer FeedbackBound

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The empirical joint distribution assigns mass `(n a z : ℝ) / totalMass n` to `(z, a)`. -/
noncomputable def empiricalJoint (n : α → β → ℕ) (hB : 0 < totalMass n) :
    ProbDist (β × α) where
  prob x := (n x.2 x.1 : ℝ) / totalMass n
  nonneg _ := by positivity
  sum_eq_one := by
    rw [← Finset.sum_div, Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [totalMass, rowMass, Nat.cast_sum] using
      (div_self (show (totalMass n : ℝ) ≠ 0 by exact_mod_cast hB.ne'))

/-- The probability of row `a` is its mass divided by the total table mass. -/
theorem sndMarginal_empiricalJoint (n : α → β → ℕ) (hB : 0 < totalMass n) (a : α) :
    (sndMarginal (empiricalJoint n hB)).prob a = (rowMass n a : ℝ) / totalMass n := by
  simp only [sndMarginal, empiricalJoint, ← Finset.sum_div, rowMass, Nat.cast_sum]

/-- In a positive-mass row, the conditional probability of a label is its count
divided by the row mass. -/
theorem condDist_empiricalJoint (n : α → β → ℕ) (hB : 0 < totalMass n)
    (a : α) (ha : 0 < rowMass n a) (z : β) :
    (condDist (empiricalJoint n hB) a).prob z = (n a z : ℝ) / rowMass n a := by
  have hrow : (rowMass n a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have htotal : (totalMass n : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  simp only [condDist, sndMarginal_empiricalJoint, ite_eq_right (div_ne_zero hrow htotal)]
  change ((n a z : ℝ) / totalMass n) / _ = _
  field_simp

/-- For a table of positive total mass, conditional entropy in bits is the joint
entropy minus the row entropy, divided by the natural logarithm of two. -/
theorem condEntropy_eq_joint_sub_marginal (n : α → β → ℕ) (hB : 0 < totalMass n) :
    condEntropy n = (shannonEntropy (empiricalJoint n hB) -
      shannonEntropy (sndMarginal (empiricalJoint n hB))) / Real.log 2 := by
  rw [shannonEntropy_chain_rule, add_sub_cancel_left, Finset.sum_div, condEntropy]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sndMarginal_empiricalJoint]
  rcases Nat.eq_zero_or_pos (rowMass n a) with ha | ha
  · simp [ha]
  · simp only [shannonEntropy, condDist_empiricalJoint n hB a ha, ← Finset.sum_div,
      mul_div_assoc]

/-- For positive total mass and positive divisor `u`, the integer certificate holds
exactly when the joint entropy minus the row entropy is at least `(r : ℝ) / u` bits. -/
theorem certificate_iff_joint_sub_marginal (n : α → β → ℕ) (u r : ℕ)
    (hu : 0 < u) (hB : 0 < totalMass n) :
    Certificate n u r ↔ (r : ℝ) / u ≤ (shannonEntropy (empiricalJoint n hB) -
      shannonEntropy (sndMarginal (empiricalJoint n hB))) / Real.log 2 := by
  rw [← condEntropy_eq_joint_sub_marginal n hB]
  exact certificate_iff_cond_entropy n u r hu hB

end Unification.EntropyCertificate

#print axioms Unification.EntropyCertificate.empiricalJoint
#print axioms Unification.EntropyCertificate.sndMarginal_empiricalJoint
#print axioms Unification.EntropyCertificate.condDist_empiricalJoint
#print axioms Unification.EntropyCertificate.condEntropy_eq_joint_sub_marginal
#print axioms Unification.EntropyCertificate.certificate_iff_joint_sub_marginal
