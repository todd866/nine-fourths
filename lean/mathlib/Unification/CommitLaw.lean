import Unification.Folds
import Unification.RegistrationCore
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The commit law of an assembly that reads a finite cut of the prime oscillators

(draft)
-/

namespace Unification.CommitLaw

open TimeInfiniteD MeasureTheory MeasureTheory.Measure Set Filter RegistrationCore
open scoped Topology ENNReal

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable (s : Finset Nat.Primes)

/-- The joint phases of the oscillators in the cut `s`. -/
abbrev Cut := s → Phase

/-- What the cut reads of a state of the whole. -/
def proj : PrimeTorus →+ Cut s where
  toFun x p := x p
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_proj : Continuous (proj s) :=
  continuous_pi fun p => continuous_apply p.val

theorem proj_surjective : Function.Surjective (proj s) := by
  intro y
  exact ⟨fun p => if h : p ∈ s then y ⟨p, h⟩ else 0, funext fun p => dite_eq_left p.property⟩

/-- The product of the normalized circle measures on the cut. -/
def cutHaar : Measure (Cut s) := Measure.pi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure (cutHaar s) := by
  unfold cutHaar; infer_instance

instance : IsAddHaarMeasure (cutHaar s) := by
  unfold cutHaar; infer_instance

private theorem eq_top_haar (μ : Measure (Cut s)) [IsProbabilityMeasure μ]
    [IsAddLeftInvariant μ] : μ = Measure.addHaarMeasure ⊤ :=
  ((Measure.addHaarMeasure_eq_iff ⊤ μ).2 (by simp)).symm

/-- **THEOREM**. The whole's Haar measure, read through the cut, is the product of the circle
measures: the cut's oscillators are independent and uniform. -/
theorem map_proj_primeHaar : Measure.map (proj s) primeHaar = cutHaar s := by
  have : IsAddHaarMeasure (Measure.map (proj s) primeHaar) :=
    isAddHaarMeasure_map_of_isFiniteMeasure _ (proj s) (continuous_proj s) (proj_surjective s)
  rw [eq_top_haar s (Measure.map (proj s) primeHaar), eq_top_haar s (cutHaar s)]

/-- The normalized measure of an arc of half-width `η` on a circle. -/
theorem haar_closedBall (c : Phase) (η : ℝ) :
    AddCircle.haarAddCircle (Metric.closedBall c η) = ENNReal.ofReal (min 1 (η / Real.pi)) := by
  have h := AddCircle.volume_closedBall (T := 2 * Real.pi) (x := c) η
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at h
  have h2 : min (2 * Real.pi) (2 * η) = 2 * Real.pi * min 1 (η / Real.pi) := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
    congr 1
    field_simp
  have h3 : ENNReal.ofReal (2 * Real.pi) * AddCircle.haarAddCircle (Metric.closedBall c η) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (min 1 (η / Real.pi)) := by
    rw [h, h2, ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.mul_right_inj (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).1 h3

/-- Relative phases against one oscillator `p₀` of the cut; `p₀` itself is kept. -/
def shear (p₀ : s) : Cut s →+ Cut s where
  toFun y p := if p = p₀ then y p else y p - y p₀
  map_zero' := by ext p; simp
  map_add' a b := by
    ext p
    by_cases h : p = p₀
    · simp [h]
    · simp only [h, ite_false, Pi.add_apply]; abel

theorem continuous_shear (p₀ : s) : Continuous (shear s p₀) := by
  refine continuous_pi fun p => ?_
  by_cases h : p = p₀
  · simpa [shear, h] using continuous_apply p₀
  · have e : (fun y : Cut s => shear s p₀ y p) = fun y => y p - y p₀ := by
      funext y; simp [shear, h]
    rw [e]
    exact (continuous_apply p).sub (continuous_apply p₀)

theorem shear_surjective (p₀ : s) : Function.Surjective (shear s p₀) := by
  intro y
  refine ⟨fun p => if p = p₀ then y p else y p + y p₀, funext fun p => ?_⟩
  by_cases h : p = p₀
  · simp [shear, h]
  · simp [shear, h]

/-- **THEOREM**. Passing to phases relative to one oscillator preserves the cut's measure. -/
theorem map_shear (p₀ : s) : Measure.map (shear s p₀) (cutHaar s) = cutHaar s := by
  have : IsAddHaarMeasure (Measure.map (shear s p₀) (cutHaar s)) :=
    isAddHaarMeasure_map_of_isFiniteMeasure _ (shear s p₀) (continuous_shear s p₀)
      (shear_surjective s p₀)
  rw [eq_top_haar s (Measure.map (shear s p₀) (cutHaar s)), eq_top_haar s (cutHaar s)]

/-- Every oscillator of the cut within `η` of the oscillator `p₀`. -/
def tube (η : ℝ) (p₀ : s) : Set (Cut s) := {y | ∀ p, dist (y p) (y p₀) ≤ η}

/-- Every oscillator of the cut within `η` of some common phase: the cut is aligned to
tolerance `η`, whatever the common phase. -/
def aligned (η : ℝ) : Set (Cut s) := {y | ∃ c : Phase, ∀ p, dist (y p) c ≤ η}

private def box (η : ℝ) (p₀ : s) : Set (Cut s) :=
  Set.pi univ fun p => if p = p₀ then univ else Metric.closedBall 0 η

private theorem tube_eq {η : ℝ} (hη : 0 ≤ η) (p₀ : s) :
    tube s η p₀ = shear s p₀ ⁻¹' box s η p₀ := by
  ext y
  simp only [tube, box, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies]
  refine forall_congr' fun p => ?_
  by_cases h : p = p₀
  · subst h; simp [shear, hη]
  · simp [shear, h, Metric.mem_closedBall, dist_eq_norm]

theorem isClosed_tube (η : ℝ) (p₀ : s) : IsClosed (tube s η p₀) := by
  rw [show tube s η p₀ = ⋂ p, {y : Cut s | dist (y p) (y p₀) ≤ η} by ext; simp [tube]]
  exact isClosed_iInter fun p => isClosed_le ((continuous_apply p).dist (continuous_apply p₀))
    continuous_const

/-- **THEOREM** (the measure of alignment with one oscillator). For `0 ≤ η`, the set where
every oscillator of the cut lies within `η` of `p₀` has measure `min 1 (η/π) ^ (M - 1)`,
`M` the number of oscillators read. -/
theorem cutHaar_tube {η : ℝ} (hη : 0 ≤ η) (p₀ : s) :
    cutHaar s (tube s η p₀) = ENNReal.ofReal (min 1 (η / Real.pi)) ^ (s.card - 1) := by
  have hbox : MeasurableSet (box s η p₀) := by
    refine MeasurableSet.univ_pi fun p => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_closedBall
  rw [tube_eq s hη, ← Measure.map_apply (continuous_shear s p₀).measurable hbox, map_shear,
    cutHaar, box, Measure.pi_pi]
  have h : ∀ p : s, AddCircle.haarAddCircle (T := 2 * Real.pi) (if p = p₀ then univ else Metric.closedBall 0 η) =
      if p = p₀ then 1 else ENNReal.ofReal (min 1 (η / Real.pi)) := by
    intro p
    split_ifs
    · exact measure_univ
    · exact haar_closedBall 0 η
  rw [Finset.prod_congr rfl fun p _ => h p, Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const, Finset.filter_ne' Finset.univ p₀, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]

theorem tube_subset_aligned (η : ℝ) (p₀ : s) : tube s η p₀ ⊆ aligned s η :=
  fun y hy => ⟨y p₀, hy⟩

theorem aligned_subset_tube (η : ℝ) (p₀ : s) : aligned s η ⊆ tube s (2 * η) p₀ := by
  rintro y ⟨c, hc⟩ p
  calc dist (y p) (y p₀) ≤ dist (y p) c + dist c (y p₀) := dist_triangle _ _ _
    _ ≤ η + η := add_le_add (hc p) (by rw [dist_comm]; exact hc p₀)
    _ = 2 * η := by ring

/-- **THEOREM** (alignment is exponentially rare in the number read). For a nonempty cut of
`M` oscillators and `0 ≤ η`, the measure of the aligned set lies between
`min 1 (η/π) ^ (M - 1)` and `min 1 (2η/π) ^ (M - 1)`. -/
theorem cutHaar_aligned {η : ℝ} (hη : 0 ≤ η) (hs : s.Nonempty) :
    ENNReal.ofReal (min 1 (η / Real.pi)) ^ (s.card - 1) ≤ cutHaar s (aligned s η) ∧
      cutHaar s (aligned s η) ≤ ENNReal.ofReal (min 1 (2 * η / Real.pi)) ^ (s.card - 1) := by
  obtain ⟨p, hp⟩ := hs
  let p₀ : s := ⟨p, hp⟩
  refine ⟨?_, ?_⟩
  · rw [← cutHaar_tube s hη p₀]
    exact measure_mono (tube_subset_aligned s η p₀)
  · rw [← cutHaar_tube s (by positivity) p₀]
    exact measure_mono (aligned_subset_tube s η p₀)

end

end Unification.CommitLaw
