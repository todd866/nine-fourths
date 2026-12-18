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

/-- The transmitted vector when a specified set of arms sends relative
readings. The reference itself is not included in this vector. -/
def encode (relative : Finset (Fin k)) (y : Fin k → ℝ) (i : Fin k) : ℝ :=
  if i ∈ relative then y i - reference S y else y i

/-- The all-relative record erases exactly a common shift. -/
theorem all_relative_eq_iff (hk : 1 ≤ k) (x y : Fin k → ℝ) :
    encode S Finset.univ x = encode S Finset.univ y ↔
      ∃ d : ℝ, x = fun i => d + y i := by
  constructor
  · intro h
    refine ⟨reference S x - reference S y, funext fun i => ?_⟩
    have hi := congrFun h i
    simp only [encode, Finset.mem_univ, ite_true] at hi
    change x i = _ + y i
    linarith
  · rintro ⟨d, rfl⟩
    funext i
    simp only [encode, Finset.mem_univ, ite_true, reference_shift S hk]
    ring

/-- An exact, noiseless record retains all the readings iff at least one
absolute reading survives. This is injectivity, without a stability bound. -/
theorem encode_injective_iff (hk : 1 ≤ k) (relative : Finset (Fin k)) :
    Function.Injective (encode S relative) ↔ ∃ i, i ∉ relative := by
  constructor
  · intro inj
    by_contra! all
    have full : relative = Finset.univ := Finset.eq_univ_of_forall all
    rw [full] at inj
    have h := inj ((all_relative_eq_iff S hk (fun _ => 1) (fun _ => 0)).mpr
      ⟨1, by simp⟩)
    exact one_ne_zero (congrFun h ⟨0, hk⟩)
  · rintro ⟨j, hj⟩ x y he
    let d := reference S x - reference S y
    have diff (i : Fin k) : x i - y i = if i ∈ relative then d else 0 := by
      have hi := congrFun he i
      by_cases h : i ∈ relative
      · simp only [encode, ite_eq_left h] at hi ⊢
        dsimp only [d]
        linarith
      · simp only [encode, ite_eq_right h] at hi ⊢
        exact sub_eq_zero.mpr hi
    have strict : (∑ i ∈ relative, kirchhoffFlow S i) < 1 := by
      have h := kirchhoffFlow_isUnitFlow hk S
      unfold IsUnitFlow at h
      rw [← h]
      calc
        _ < ∑ i ∈ insert j relative, kirchhoffFlow S i := by
          rw [Finset.sum_insert hj]
          exact lt_add_of_pos_left _ (kirchhoffFlow_pos hk S j)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => (kirchhoffFlow_pos hk S i).le)
    have same : d = (∑ i ∈ relative, kirchhoffFlow S i) * d := by
      calc
        _ = ∑ i, kirchhoffFlow S i * (x i - y i) := by
          simp only [d, reference, mul_sub, Finset.sum_sub_distrib]
        _ = _ := by simp [diff, mul_ite, Finset.sum_mul]
    have zero : d = 0 := by
      by_contra hn
      exact strict.ne (mul_right_cancel₀ hn (same.symm.trans (one_mul d).symm))
    exact funext fun i => sub_eq_zero.mp (by simp [diff, zero])

/-- On three equal arms, replacing either one or two readings by their
residuals preserves exact recoverability but changes the quadratic loss. -/
theorem distinct_loss_injective :
    Function.Injective (encode unitTripod {0}) ∧
    Function.Injective (encode unitTripod {0, 1}) ∧
    loss unitTripod (port 0) = 8 / 3 ∧
    loss unitTripod (fun i => port 0 i + port 1 i) = 7 / 3 := by
  refine ⟨(encode_injective_iff _ (by decide) _).mpr ⟨2, by decide⟩,
    (encode_injective_iff _ (by decide) _).mpr ⟨2, by decide⟩, (unit_protocols 0).2.1, ?_⟩
  rw [loss_formula _ (by decide)]
  norm_num [unitTripod, StarNetwork.uniform, StarNetwork.totalWeight, port,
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
#print axioms Unification.DetectorReference.all_relative_eq_iff
#print axioms Unification.DetectorReference.encode_injective_iff
#print axioms Unification.DetectorReference.distinct_loss_injective
