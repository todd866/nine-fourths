import Unification.Restoring
import Unification.StatAudit.Basic
import Unification.WriteFluctuation

/-!
# Threshold records

This model treats noise as variation discarded by a particular registration.
A threshold is a restoring write. Unregistered variation that the threshold would
discard on its own can carry a subthreshold input into the record. This is
stochastic resonance (conventionally, noise-enhanced detection) in a finite model.
The comparison uses mutual information in nats, defined as `H(record) - H(record | input)`.
-/

namespace Unification.ThresholdRecord

open Landauer
open scoped BigOperators

/-- The Boolean record fires exactly at and above the threshold. -/
noncomputable def threshold (θ₀ x : ℝ) : Bool := decide (θ₀ ≤ x)

/-- The Boolean readout reports exactly the above-threshold class. -/
theorem threshold_fires (θ₀ x : ℝ) : threshold θ₀ x = true ↔ θ₀ ≤ x := by
  simp [threshold]

/-- Suppose a countable set of records suffices to realise every real drive.
Except at countably many thresholds, some record then admits both responses.
Indeed, witnesses at two different predictable thresholds must carry different
records, since the higher threshold separates them. -/
theorem blind_except_countable {X Y : Type*} (stat : X → Y) (drive : X → ℝ)
    {S : Set Y} (hS : S.Countable) (realise : ∀ y, ∃ x, drive x = y ∧ stat x ∈ S) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ θ ∉ E,
      StatAudit.BlindSpot stat (fun x => threshold θ (drive x) = true) := by
  choose x hx hs using realise
  let E := {θ : ℝ | ¬ StatAudit.BlindSpot stat (fun z => threshold θ (drive z) = true)}
  have le_of_same {a b : ℝ} (ha : a ∈ E) (he : stat (x a) = stat (x b)) : a ≤ b := by
    by_contra hn
    apply ha
    refine StatAudit.BlindSpot.ofPair (x a) (x b) he ?_ ?_
    · exact (threshold_fires _ _).mpr (hx a).ge
    · intro h
      exact hn ((threshold_fires _ _).mp h |>.trans (hx b).le)
  have hinj : Set.InjOn (fun y => stat (x y)) E := by
    intro a ha b hb he
    exact le_antisymm (le_of_same ha he) (le_of_same hb he.symm)
  have hmap : Set.MapsTo (fun y => stat (x y)) E S := fun y _ => hs y
  exact ⟨E, hmap.countable_of_injOn hinj hS, fun _ he => not_not.mp he⟩

/-- The threshold and one point below it represent the two classes. -/
noncomputable def thresholdPartition (θ₀ : ℝ) : Restoring.TolerancePartition ℝ Bool where
  classOf := threshold θ₀
  representative b := if b then θ₀ else θ₀ - 1
  classOf_representative b := by
    cases b <;> simp [threshold]

/-- Reading the Boolean class and restoring to its representative implement the same write. -/
theorem threshold_restores (θ₀ : ℝ) :
    Restoring.IsRestoring (thresholdPartition θ₀)
      ((thresholdPartition θ₀).representative ∘ threshold θ₀) := fun _ => rfl

variable {S V : Type*} [Fintype S] [Fintype V]

/-- The conditional record law uses the same variation distribution for every input.
Thus the prior and variation are sampled independently. -/
noncomputable def recordGiven (θ₀ : ℝ) (variation : ProbDist V) (ξ : V → ℝ)
    (s : ℝ) : ProbDist Bool where
  prob b := ∑ v, if threshold θ₀ (s + ξ v) = b then variation.prob v else 0
  nonneg b := Finset.sum_nonneg fun v _ => by split_ifs <;> simp [variation.nonneg]
  sum_eq_one := by
    rw [Finset.sum_comm, ← variation.sum_eq_one]
    apply Finset.sum_congr rfl
    intro v _
    cases threshold θ₀ (s + ξ v) <;> simp

/-- Average a finite channel's conditional record laws under the input prior. -/
noncomputable def recordMarginal (prior : ProbDist S) (channel : S → ProbDist Bool) :
    ProbDist Bool where
  prob b := ∑ i, prior.prob i * (channel i).prob b
  nonneg b := Finset.sum_nonneg fun i _ => mul_nonneg (prior.nonneg i) ((channel i).nonneg b)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
    exact prior.sum_eq_one

/-- Mutual information of the finite joint law `p(i, b) = p(i) p(b | i)`, in nats. -/
noncomputable def mutualInformation (prior : ProbDist S) (channel : S → ProbDist Bool) : ℝ :=
  shannonEntropy (recordMarginal prior channel) -
    ∑ i, prior.prob i * shannonEntropy (channel i)

private theorem const_record_information (prior : ProbDist S) (law : ProbDist Bool) :
    mutualInformation prior (fun _ => law) = 0 := by
  have marginal : recordMarginal prior (fun _ => law) = law := by
    ext b
    simp [recordMarginal, ← Finset.sum_mul, prior.sum_eq_one]
  simp [mutualInformation, marginal, ← Finset.sum_mul, prior.sum_eq_one]

/-- Zero variation gives a constant false record and zero mutual information. -/
theorem subthreshold_no_record (θ₀ : ℝ) (prior : ProbDist S) (s : S → ℝ)
    (subthreshold : ∀ i, s i < θ₀) :
    (∀ i, threshold θ₀ (s i) = false) ∧
      mutualInformation prior (fun i => recordGiven θ₀ (ProbDist.pointMass ())
        (fun _ => 0) (s i)) = 0 := by
  have silent (i : S) : threshold θ₀ (s i) = false := by
    simp [threshold, (subthreshold i).not_ge]
  refine ⟨silent, ?_⟩
  have channel : (fun i => recordGiven θ₀ (ProbDist.pointMass ()) (fun _ => 0) (s i)) =
      fun _ => ProbDist.pointMass false := by
    funext i
    ext b
    cases b <;> simp [recordGiven, silent, ProbDist.pointMass]
  rw [channel, const_record_information]

/-- A common firing probability, including saturation, makes the entire record law
independent of the input and returns the mutual information to zero. -/
theorem too_much_variation (θ₀ : ℝ) (prior : ProbDist S) (s : S → ℝ)
    (variation : ProbDist V) (ξ : V → ℝ) (p : ℝ)
    (same : ∀ i, (recordGiven θ₀ variation ξ (s i)).prob true = p) :
    mutualInformation prior (fun i => recordGiven θ₀ variation ξ (s i)) = 0 := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp prior.card_pos
  let law := recordGiven θ₀ variation ξ (s i₀)
  have channel : (fun i => recordGiven θ₀ variation ξ (s i)) = fun _ => law := by
    funext i
    have hi := (recordGiven θ₀ variation ξ (s i)).sum_eq_one
    have hi₀ := law.sum_eq_one
    rw [Fintype.sum_bool, same i] at hi
    rw [Fintype.sum_bool, show law.prob true = p from same i₀] at hi₀
    ext b
    cases b
    · linarith only [hi, hi₀]
    · exact (same i).trans (same i₀).symm
  rw [channel, const_record_information]

/-- When every draw crosses the threshold for every input, the record is always true. -/
theorem saturated_no_information (θ₀ : ℝ) (prior : ProbDist S) (s : S → ℝ)
    (variation : ProbDist V) (ξ : V → ℝ) (crosses : ∀ i v, θ₀ ≤ s i + ξ v) :
    mutualInformation prior (fun i => recordGiven θ₀ variation ξ (s i)) = 0 := by
  apply too_much_variation θ₀ prior s variation ξ 1
  intro i
  simp [recordGiven, threshold, crosses, variation.sum_eq_one]

/-- The two equally likely labels in the example carry values `0` and `a`. -/
noncomputable def twoPoint (a : ℝ) (b : Bool) : ℝ := WriteFluctuation.latchEnergy a b

/-- Only the numerical two-level map is shared. No energy interpretation is required. -/
theorem twoPoint_eq_latchEnergy (a : ℝ) : twoPoint a = WriteFluctuation.latchEnergy a := rfl

/-- Fair input on `{0, 1}`, fair independent variation on `{0, a}`, and threshold `2`. -/
noncomputable def twoPointInformation (a : ℝ) : ℝ :=
  mutualInformation ProbDist.uniformBit
    (fun i => recordGiven 2 ProbDist.uniformBit (twoPoint a) (twoPoint 1 i))

/-- At intermediate spread `1`, the conditional firing probabilities are `0` and `1/2`,
giving marginal firing probability `1/4` and exactly `¾ log(4/3)` nats. -/
theorem variation_enables_record :
    twoPointInformation 1 = (3 / 4 : ℝ) * Real.log (4 / 3) ∧ 0 < twoPointInformation 1 := by
  have row₀ : recordGiven 2 ProbDist.uniformBit (twoPoint 1) (twoPoint 1 false) =
      ProbDist.pointMass false := by
    ext b
    cases b <;> norm_num [recordGiven, twoPoint, WriteFluctuation.latchEnergy,
        threshold, Fintype.sum_bool,
      ProbDist.uniformBit, ProbDist.uniform, ProbDist.pointMass]
  have row₁ : recordGiven 2 ProbDist.uniformBit (twoPoint 1) (twoPoint 1 true) =
      ProbDist.uniformBit := by
    ext b
    cases b <;> norm_num [recordGiven, twoPoint, WriteFluctuation.latchEnergy,
        threshold, Fintype.sum_bool,
      ProbDist.uniformBit, ProbDist.uniform]
  have marginal (b : Bool) : (recordMarginal ProbDist.uniformBit
      (fun i => recordGiven 2 ProbDist.uniformBit (twoPoint 1) (twoPoint 1 i))).prob b =
        if b then 1 / 4 else 3 / 4 := by
    simp only [recordMarginal, Fintype.sum_bool, row₀, row₁]
    cases b <;> norm_num [ProbDist.uniformBit, ProbDist.uniform, ProbDist.pointMass]
  have log₄ : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  have log₃ : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have exactValue : twoPointInformation 1 = (3 / 4 : ℝ) * Real.log (4 / 3) := by
    unfold twoPointInformation mutualInformation
    rw [Fintype.sum_bool]
    dsimp only
    rw [row₀, row₁, shannonEntropy_pointMass, shannonEntropy_uniformBit]
    rw [shannonEntropy, Fintype.sum_bool, marginal, marginal]
    norm_num [ProbDist.uniformBit, ProbDist.uniform, Real.negMulLog, log₄, log₃]
    ring
  exact ⟨exactValue, exactValue.symm ▸ mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩

/-- The very same family has zero information at spread `0` and at all spreads
at least `2`. At the upper endpoint both inputs fire exactly on the upper draw. -/
theorem twoPoint_endpoints : twoPointInformation 0 = 0 ∧
    ∀ a, 2 ≤ a → twoPointInformation a = 0 := by
  constructor
  · have row (i : Bool) : recordGiven 2 ProbDist.uniformBit (twoPoint 0) (twoPoint 1 i) =
        ProbDist.pointMass false := by
      ext b
      cases i <;> cases b <;> norm_num [recordGiven, twoPoint, WriteFluctuation.latchEnergy,
        threshold, Fintype.sum_bool,
        ProbDist.uniformBit, ProbDist.uniform, ProbDist.pointMass]
    simpa only [twoPointInformation, row] using
      const_record_information ProbDist.uniformBit (ProbDist.pointMass false)
  · intro a ha
    apply too_much_variation _ _ _ _ _ (1 / 2)
    have ha' : (2 : ℝ) ≤ 1 + a := by linarith
    intro i
    cases i <;> norm_num [recordGiven, twoPoint, WriteFluctuation.latchEnergy,
        threshold, Fintype.sum_bool, ha, ha',
      ProbDist.uniformBit, ProbDist.uniform]

end Unification.ThresholdRecord

#print axioms Unification.ThresholdRecord.blind_except_countable
#print axioms Unification.ThresholdRecord.twoPoint_eq_latchEnergy
