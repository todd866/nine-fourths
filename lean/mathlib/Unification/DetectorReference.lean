import Unification.TripodElectrical

/-!
# A shared reference for detector readings

A detector reports a common scalar signal plus an error. The model assigns
the quadratic loss ∑ aᵢ zᵢ² to an error with coefficients z. This is the
variance formula for centered uncorrelated errors of variances aᵢ.

A hub estimates the signal by a linear combination preserving constants.
An arm can retain its reading or report the difference from the estimate.
We count the resulting squared errors, with the hub available as side
information. This is a detector protocol. It does not price production
of the reference, give an entropy, or assert a tensor restriction.
-/

namespace Unification.DetectorReference
open TripodElectrical
noncomputable section

variable {k : ℕ} (S : StarNetwork k)

/-- The shared reference is the inverse-variance weighted combination of the readings. -/
def reference (y : Fin k → ℝ) : ℝ :=
  ∑ i, kirchhoffFlow S i * y i

theorem reference_shift (hk : 1 ≤ k) (y : Fin k → ℝ) (s : ℝ) :
    reference S (fun i => s + y i) = s + reference S y := by
  have h : ∑ i, kirchhoffFlow S i = 1 := kirchhoffFlow_isUnitFlow hk S
  simp only [reference, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul]

/-- Internal states may have any type. Two preparations with the same
readings give identical references, even if the preparations differ. -/
theorem same_readings {E : Fin k → Type*} (read : ∀ i, E i → ℝ)
    (x y : ∀ i, E i) (h : ∀ i, read i (x i) = read i (y i)) :
    reference S (fun i => read i (x i)) = reference S (fun i => read i (y i)) :=
  congrArg (reference S) (funext h)

theorem reference_optimal (hk : 1 ≤ k) {z : Fin k → ℝ} (hz : IsUnitFlow z) :
    thomsonEnergy S (kirchhoffFlow S) ≤ thomsonEnergy S z ∧
    (thomsonEnergy S z = thomsonEnergy S (kirchhoffFlow S) ↔ z = kirchhoffFlow S) := by
  rw [thomsonEnergy_kirchhoffFlow hk S]
  exact thomson_principle hk S hz

/-- Coefficients of one raw detector error. -/
def port (i j : Fin k) : ℝ := if i = j then 1 else 0

theorem port_loss (i : Fin k) : thomsonEnergy S (port i) = S.arm i := by
  simp [thomsonEnergy, port, ite_pow]

/-- Pair differences in the same loss model recover the pair distances. -/
theorem pair_loss (i j : Fin k) :
    thomsonEnergy S (fun l => port i l - port j l) = S.leafDist i j := by
  by_cases h : i = j
  · simp [h, thomsonEnergy, StarNetwork.leafDist]
  have split (l : Fin k) :
      S.arm l * (port i l - port j l)^2 =
        S.arm l * port i l ^ 2 + S.arm l * port j l ^ 2 := by
    by_cases hil : i = l
    · subst l
      simp [port, Ne.symm h]
    · simp [port, hil]
  simp only [thomsonEnergy, split, Finset.sum_add_distrib, StarNetwork.leafDist, ite_eq_right h]
  exact congrArg₂ (· + ·) (port_loss S i) (port_loss S j)

/-- Loss of the error in yᵢ minus the shared reference. -/
def residual (i : Fin k) : ℝ :=
  thomsonEnergy S (fun j => port i j - kirchhoffFlow S j)

theorem residual_loss (hk : 1 ≤ k) (i : Fin k) :
    residual S i = S.arm i - S.effResistance := by
  have flow : IsUnitFlow (port i) := by simp [IsUnitFlow, port]
  have h := thomson_pythagorean hk S flow
  rw [port_loss] at h
  unfold residual
  linarith

/-- Arm i uses the residual on a fraction fᵢ of trials and its raw reading
on the rest. The formulas also hold for unrestricted real weights. -/
def loss (f : Fin k → ℝ) : ℝ :=
  ∑ i, ((1 - f i) * thomsonEnergy S (port i) + f i * residual S i)

theorem loss_formula (hk : 1 ≤ k) (f : Fin k → ℝ) :
    loss S f = S.totalWeight - (∑ i, f i) * S.effResistance := by
  unfold loss StarNetwork.totalWeight
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [port_loss, residual_loss S hk]; ring

/-- The branching benchmark is attained exactly at one residual per trial
on average. This protocol condition is independent of the pair distances. -/
theorem loss_eq_dStar_iff (hk : 1 ≤ k) (f : Fin k → ℝ) :
    loss S f = S.dStar ↔ ∑ i, f i = 1 := by
  rw [loss_formula S hk, StarNetwork.dStar, sub_right_inj]
  exact ⟨fun h => mul_right_cancel₀ (S.effResistance_pos hk).ne'
    (h.trans (one_mul S.effResistance).symm), fun h => by rw [h, one_mul]⟩

/-- Same hub and pair losses. Raw, one residual, and all residuals give
different totals. The hub itself does not pick the middle rule. -/
theorem unit_protocols (i : Fin 3) :
    loss unitTripod (fun _ => 0) = 3 ∧
    loss unitTripod (port i) = 8 / 3 ∧
    loss unitTripod (fun _ => 1) = 2 ∧
    6 / loss unitTripod (port i) = 9 / 4 := by
  have one : loss unitTripod (port i) = 8 / 3 :=
    ((loss_eq_dStar_iff _ (by decide) _).mpr (by simp [port])).trans unitTripod_dStar
  rw [one, loss_formula _ (by decide), loss_formula _ (by decide)]
  norm_num [unitTripod, StarNetwork.uniform, StarNetwork.totalWeight,
    StarNetwork.effResistance, StarNetwork.totalConductance, StarNetwork.conductance, Fin.sum_univ_three]

end
end Unification.DetectorReference
#print axioms Unification.DetectorReference.reference_shift
#print axioms Unification.DetectorReference.same_readings
#print axioms Unification.DetectorReference.reference_optimal
#print axioms Unification.DetectorReference.port_loss
#print axioms Unification.DetectorReference.pair_loss
#print axioms Unification.DetectorReference.residual_loss
#print axioms Unification.DetectorReference.loss_formula
#print axioms Unification.DetectorReference.loss_eq_dStar_iff
#print axioms Unification.DetectorReference.unit_protocols
