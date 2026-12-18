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

/-! ### The long-run occupation of a set of readings -/

theorem continuous_primeFlow : Continuous primeFlow :=
  continuous_pi fun _ => (AddCircle.continuous_mk' _).comp (continuous_id.mul continuous_const)

/-- What the cut reads at label `t`, the whole having been in state `x` at label `0`. -/
def reading (x : PrimeTorus) (t : ℝ) : Cut s := proj s (x + primeFlow t)

theorem continuous_reading (x : PrimeTorus) : Continuous (reading s x) :=
  (continuous_proj s).comp (continuous_const.add continuous_primeFlow)

/-- The length of label in `(0, t]` along which the cut's reading lies in `A`. -/
def occupation (A : Set (Cut s)) (x : PrimeTorus) (t : ℝ) : ℝ :=
  (volume (Ioc 0 t ∩ reading s x ⁻¹' A)).toReal

private theorem occ_ne_top (A : Set (Cut s)) (x : PrimeTorus) (t : ℝ) :
    volume (Ioc 0 t ∩ reading s x ⁻¹' A) ≠ ∞ :=
  ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne

theorem occupation_mono (A : Set (Cut s)) (x : PrimeTorus) : Monotone (occupation s A x) :=
  fun _ b hab => ENNReal.toReal_mono (occ_ne_top s A x b)
    (measure_mono (inter_subset_inter_left _ (Ioc_subset_Ioc_right hab)))

theorem occupation_mono_set {A B : Set (Cut s)} (h : A ⊆ B) (x : PrimeTorus) (t : ℝ) :
    occupation s A x t ≤ occupation s B x t :=
  ENNReal.toReal_mono (occ_ne_top s B x t)
    (measure_mono (inter_subset_inter_right _ (preimage_mono h)))

/-- Time averages of a continuous reading of the cut converge to its Haar average. -/
theorem tendsto_avg (g : C(Cut s, ℝ)) (x : PrimeTorus) :
    Tendsto (fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, g (reading s x t)) atTop
      (𝓝 (∫ y, g y ∂cutHaar s)) := by
  let f : C(PrimeTorus, ℂ) :=
    ⟨fun z => (g (proj s z) : ℂ), Complex.continuous_ofReal.comp (g.continuous.comp (continuous_proj s))⟩
  have h := (primeFlow_uniform_haar f).tendsto_at x
  have e1 : ∀ T, TimeLineHull.timeAvg (fun t => f (x + primeFlow t)) T =
      ((T⁻¹ * ∫ t in (0 : ℝ)..T, g (reading s x t) : ℝ) : ℂ) := by
    intro T
    simp only [TimeLineHull.timeAvg, f, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.real_smul]
    rfl
  have e2 : ∫ y, f y ∂primeHaar = ((∫ y, g y ∂cutHaar s : ℝ) : ℂ) := by
    simp only [f, ContinuousMap.coe_mk]
    rw [integral_complex_ofReal, ← map_proj_primeHaar,
      integral_map (continuous_proj s).aemeasurable g.continuous.aestronglyMeasurable]
  rw [e2] at h
  have h' := (Complex.continuous_re.tendsto _).comp (h.congr e1)
  simpa only [Function.comp_def, Complex.ofReal_re] using h'

private theorem occupation_le_integral {F : Set (Cut s)} (hF : MeasurableSet F)
    (g : C(Cut s, ℝ)) (h1 : ∀ y ∈ F, 1 ≤ g y) (h0 : ∀ y, 0 ≤ g y) (x : PrimeTorus) {T : ℝ}
    (hT : 0 ≤ T) : occupation s F x T ≤ ∫ t in (0 : ℝ)..T, g (reading s x t) := by
  have hc : Continuous fun t => g (reading s x t) := g.continuous.comp (continuous_reading s x)
  have hS : MeasurableSet (Ioc 0 T ∩ reading s x ⁻¹' F) :=
    measurableSet_Ioc.inter ((continuous_reading s x).measurable hF)
  have hint : IntegrableOn (fun t => g (reading s x t)) (Ioc 0 T) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hT]
  calc occupation s F x T = ∫ _ in Ioc 0 T ∩ reading s x ⁻¹' F, (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
    _ ≤ ∫ t in Ioc 0 T ∩ reading s x ⁻¹' F, g (reading s x t) :=
        setIntegral_mono_on (integrableOn_const (occ_ne_top s F x T))
          (hint.mono_set inter_subset_left) hS fun t ht => h1 _ ht.2
    _ ≤ ∫ t in Ioc 0 T, g (reading s x t) :=
        setIntegral_mono_set hint (ae_of_all _ fun t => h0 _)
          (Eventually.of_forall inter_subset_left)

/-- **THEOREM** (unique ergodicity, upper half). For a closed set `F` of readings and any
`γ` above its Haar measure, the label length spent in `F` up to `T` is eventually below `γ T`,
from every starting state of the whole. -/
theorem occupation_upper {F : Set (Cut s)} (hF : IsClosed F) (x : PrimeTorus) {γ : ℝ}
    (hγ : (cutHaar s F).toReal < γ) : ∀ᶠ T in atTop, occupation s F x T < γ * T := by
  have hlt : cutHaar s F < ENNReal.ofReal γ :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 hγ
  obtain ⟨U, hFU, hU, hμU⟩ := Set.exists_isOpen_lt_of_lt F _ hlt
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hF
    (disjoint_compl_left_iff_subset.2 hFU)
  have hint : ∫ y, g y ∂cutHaar s < γ := by
    have hle : ∫ y, g y ∂cutHaar s ≤ ∫ y, U.indicator 1 y ∂cutHaar s := by
      refine integral_mono (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ((integrable_const 1).indicator hU.measurableSet)
        fun y => ?_
      by_cases hy : y ∈ U
      · simp [hy, (hg01 y).2]
      · simp [hy, hg0 (mem_compl hy)]
    rw [integral_indicator_one hU.measurableSet] at hle
    have : (cutHaar s U).toReal < γ :=
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hμU |>.trans_le
        (by rw [ENNReal.toReal_ofReal (le_of_lt (lt_of_le_of_lt ENNReal.toReal_nonneg hγ))])
    exact hle.trans_lt this
  filter_upwards [(tendsto_avg s g x).eventually (gt_mem_nhds hint), eventually_gt_atTop 0]
    with T hT hT0
  have hocc := occupation_le_integral s hF.measurableSet g (fun y hy => (hg1 hy).ge)
    (fun y => (hg01 y).1) x hT0.le
  rw [inv_mul_lt_iff₀ hT0] at hT
  linarith

theorem occupation_add_compl {A : Set (Cut s)} (hA : MeasurableSet A) (x : PrimeTorus) {T : ℝ}
    (hT : 0 ≤ T) : occupation s A x T + occupation s Aᶜ x T = T := by
  unfold occupation
  rw [← ENNReal.toReal_add (occ_ne_top s A x T) (occ_ne_top s Aᶜ x T), preimage_compl,
    ← sdiff_eq, measure_inter_add_sdiff _ ((continuous_reading s x).measurable hA), Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hT]

/-- **THEOREM** (unique ergodicity, lower half). For an open set `U` of readings and any `γ`
below its Haar measure, the label length spent in `U` up to `T` eventually exceeds `γ T`. -/
theorem occupation_lower {U : Set (Cut s)} (hU : IsOpen U) (x : PrimeTorus) {γ : ℝ}
    (hγ : γ < (cutHaar s U).toReal) : ∀ᶠ T in atTop, γ * T < occupation s U x T := by
  have hc : (cutHaar s Uᶜ).toReal = 1 - (cutHaar s U).toReal := by
    rw [prob_compl_eq_one_sub hU.measurableSet, ENNReal.toReal_sub_of_le prob_le_one
      ENNReal.one_ne_top, ENNReal.toReal_one]
  filter_upwards [occupation_upper s hU.isClosed_compl x (γ := 1 - γ) (by rw [hc]; linarith),
    eventually_ge_atTop 0] with T hT hT0
  have := occupation_add_compl s hU.measurableSet x hT0
  nlinarith

end

end Unification.CommitLaw
