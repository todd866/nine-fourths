import Unification.Folds
import Unification.RegistrationCore
import Unification.SharedEvent
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The commit law of an assembly that reads a finite cut of the prime oscillators

This module is the commit-law instance of `RegistrationCore` behind *Coherence Time*
(BioSystems 263, 105755). See `docs/COMMIT_LAW.md` for the comparison with the paper.

**Model.** The whole is the prime flow `TimeInfiniteD.primeFlow`: oscillator `p` at phase
`t · log p`, the real `t` a label along the history, not a time. An assembly reads a finite cut
`s` of `M` oscillators (`reading s x t`, the whole having been in state `x` at label `0`). A
*commit* is alignment of the cut: every oscillator within `η` of one of them (`tube`) or of some
common phase (`aligned`), held for a dwell `d`.

**THEOREMS.**
* `map_proj_primeHaar`: the whole's Haar measure, read through the cut, is the product of the
  normalized circle measures (`cutHaar`).
* `cutHaar_tube`: alignment with `p₀` within `η ≥ 0` has measure `min 1 (η/π) ^ (M - 1)`.
  `cutHaar_aligned`: alignment to a common phase lies between `min 1 (η/π) ^ (M - 1)` and
  `min 1 (2η/π) ^ (M - 1)`.
* `occupation_upper`, `occupation_lower`: from every state of the whole, the label length that
  the reading spends in a closed set is eventually below `γ T` for every `γ` above its measure,
  and in an open set eventually above `γ T` for every `γ` below its measure (unique ergodicity of
  the prime flow, `TimeInfiniteD.primeFlow_uniform_haar`).
* `tube_rate` (the exact rate law): for `η > 0` the fraction of label spent aligned with `p₀`
  converges to `min 1 (η/π) ^ (M - 1)`. `aligned_rate`: the same for a common phase, between the
  two bounds above.
* `commits_le_occupation`, `commit_rate_upper`, `aligned_commit_rate`: a record of commits, each
  held for the dwell `d` on its own stretch, has at most `occupation / d` entries; so the long-run
  number of commits per unit label is at most `min 1 (2η/π) ^ (M - 1) / d`, and the mean label
  between commits is at least `d / min 1 (2η/π) ^ (M - 1)`.
* `insideCount`, `commitCount`, `commit_two_clocks`: the turns of the assembly's own oscillators
  (inside count) and the committed label length (commit count, what a downstream reader
  registers) are both unending `TickCount`s; they share no clock, because there are commit-free
  stretches on which the commit count stops while the inside count runs on (`between_commits`,
  `exists_commit_free`); and the inside count per unit of commit count converges to
  `(L / 2π) / (η/π) ^ (M - 1)`, `L = ∑ log p` (`inside_per_commit`).
* `reading_law_singular`: from a definite state the law of the reading is a point mass at every
  label, singular to Haar measure: no total-variation mixing time exists, and none is needed for
  the rate law.
* `slow_combination`: from `TimeInfiniteD.exists_exponential_firstOpposite`, a cut of at least
  `8q` oscillators has a signed unit combination of at least `q` of them whose phase moves by at
  most `|t| L / 2^q` over label length `t`. The first-opposite bound is therefore a bound on how
  slowly the cut can decorrelate in some direction, not a bound on the wait for alignment.

* `threshold_commit_law`: a commit by `SharedEvent` threshold registration. For `θ` in the
  window `(M - 1)²/M < θ ≤ M` (the port registers the full aligned population and no proper
  subset, `SharedEvent.order_registration_iff`), every reading passing the threshold is aligned
  within `arccos (√(θ M) - (M - 1))` (`threshold_subset_aligned`), so threshold commits obey the
  same wait law. Conversely alignment within `η ≤ π/2` passes the threshold `M cos² η`
  (`aligned_subset_threshold`).

**READING** (not proved here). The commit count is the assembly's registration as seen by its
readers; the inside count is its own oscillators' turns. Between commits the one stops and the
other runs on: the case of premise 6 for a mind. The ratio law is the paper's
`τ_subj ∝ D_eff / Γ_commit` with `D_eff` the number of oscillators read, weighted by frequency.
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

/-! ### The exact rate law for alignment -/

theorem cutHaar_tube_toReal {η : ℝ} (hη : 0 ≤ η) (p₀ : s) :
    (cutHaar s (tube s η p₀)).toReal = min 1 (η / Real.pi) ^ (s.card - 1) := by
  rw [cutHaar_tube s hη, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg hη Real.pi_pos.le))]

/-- Every oscillator of the cut strictly within `η` of `p₀`. -/
def openTube (η : ℝ) (p₀ : s) : Set (Cut s) := {y | ∀ p, dist (y p) (y p₀) < η}

theorem isOpen_openTube (η : ℝ) (p₀ : s) : IsOpen (openTube s η p₀) := by
  rw [show openTube s η p₀ = ⋂ p, {y : Cut s | dist (y p) (y p₀) < η} by ext; simp [openTube]]
  exact isOpen_iInter_of_finite fun p =>
    isOpen_lt ((continuous_apply p).dist (continuous_apply p₀)) continuous_const

/-- **THEOREM** (the exact rate law). Let `0 < η`. From every state of the whole, the fraction of
label in `(0, T]` along which every oscillator of the cut lies within `η` of `p₀` converges to
`min 1 (η/π) ^ (M - 1)`, `M` the number of oscillators read. -/
theorem tube_rate {η : ℝ} (hη : 0 < η) (p₀ : s) (x : PrimeTorus) :
    Tendsto (fun T => occupation s (tube s η p₀) x T / T) atTop
      (𝓝 (min 1 (η / Real.pi) ^ (s.card - 1))) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hcont : ContinuousAt (fun e : ℝ => min 1 (e / Real.pi) ^ (s.card - 1)) η :=
      ((continuous_const.min (continuous_id.div_const _)).pow _).continuousAt
    have hev : ∀ᶠ e in 𝓝[<] η, a < min 1 (e / Real.pi) ^ (s.card - 1) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ha)
    obtain ⟨e, hae, he⟩ := (hev.and (Ioo_mem_nhdsLT hη)).exists
    have hsub1 : tube s e p₀ ⊆ openTube s η p₀ := fun y hy p => (hy p).trans_lt he.2
    have hsub2 : openTube s η p₀ ⊆ tube s η p₀ := fun y hy p => (hy p).le
    have hμ : a < (cutHaar s (openTube s η p₀)).toReal := by
      refine hae.trans_le ?_
      rw [← cutHaar_tube_toReal s he.1.le]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub1)
    filter_upwards [occupation_lower s (isOpen_openTube s η p₀) x hμ, eventually_gt_atTop 0]
      with T hT hT0
    rw [lt_div_iff₀ hT0]
    exact hT.trans_le (occupation_mono_set s hsub2 x T)
  · filter_upwards [occupation_upper s (isClosed_tube s η p₀) x (γ := b)
      (by rw [cutHaar_tube_toReal s hη.le]; exact hb), eventually_gt_atTop 0] with T hT hT0
    rw [div_lt_iff₀ hT0]
    exact hT

/-- **THEOREM** (the rate law for alignment to a common phase). Let `0 < η` and let the cut be
nonempty, with `M` oscillators. The long-run fraction of label along which all of them lie within
`η` of some common phase is eventually above every number below `min 1 (η/π) ^ (M - 1)` and
eventually below every number above `min 1 (2η/π) ^ (M - 1)`. -/
theorem aligned_rate {η : ℝ} (hη : 0 < η) (hs : s.Nonempty) (x : PrimeTorus) :
    (∀ a < min 1 (η / Real.pi) ^ (s.card - 1),
      ∀ᶠ T in atTop, a < occupation s (aligned s η) x T / T) ∧
    (∀ b > min 1 (2 * η / Real.pi) ^ (s.card - 1),
      ∀ᶠ T in atTop, occupation s (aligned s η) x T / T < b) := by
  obtain ⟨p, hp⟩ := hs
  let p₀ : s := ⟨p, hp⟩
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [(tendsto_order.1 (tube_rate s hη p₀ x)).1 a ha, eventually_gt_atTop 0]
      with T hT hT0
    exact hT.trans_le (div_le_div_of_nonneg_right
      (occupation_mono_set s (tube_subset_aligned s η p₀) x T) hT0.le)
  · filter_upwards [(tendsto_order.1 (tube_rate s (by positivity : 0 < 2 * η) p₀ x)).2 b hb,
      eventually_gt_atTop 0] with T hT hT0
    exact (div_le_div_of_nonneg_right
      (occupation_mono_set s (aligned_subset_tube s η p₀) x T) hT0.le).trans_lt hT

/-! ### Commits: alignment held for a dwell -/

/-- **THEOREM**. A record of commits, each an alignment held for the dwell `d` on its own
stretch `[a, a + d)` of label inside `(0, T]`, the stretches disjoint, has at most
`occupation / d` entries: `card · d ≤ occupation`. -/
theorem commits_le_occupation {A : Set (Cut s)} (x : PrimeTorus) {d T : ℝ} (hd : 0 ≤ d)
    (C : Finset ℝ) (hdisj : (C : Set ℝ).PairwiseDisjoint fun a => Ico a (a + d))
    (hin : ∀ a ∈ C, Ico a (a + d) ⊆ Ioc 0 T ∩ reading s x ⁻¹' A) :
    (C.card : ℝ) * d ≤ occupation s A x T := by
  have hU : volume (⋃ a ∈ C, Ico a (a + d)) = ∑ a ∈ C, volume (Ico a (a + d)) :=
    measure_biUnion_finset hdisj fun a _ => measurableSet_Ico
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul] at hU
  have hle := ENNReal.toReal_mono (occ_ne_top s A x T) (measure_mono (iUnion₂_subset hin))
  rw [hU, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hd] at hle
  exact hle

/-- **THEOREM** (the commit rate is bounded by the measure of the acceptance set). For a closed
acceptance set `F`, dwell `0 < d` and any `γ` with `μ(F) < γ d`, eventually every commit record
in `(0, T]` has fewer than `γ T` commits. -/
theorem commit_rate_upper {F : Set (Cut s)} (hF : IsClosed F) (x : PrimeTorus) {d γ : ℝ}
    (hd : 0 < d) (hγ : (cutHaar s F).toReal < γ * d) :
    ∀ᶠ T in atTop, ∀ C : Finset ℝ, (C : Set ℝ).PairwiseDisjoint (fun a => Ico a (a + d)) →
      (∀ a ∈ C, Ico a (a + d) ⊆ Ioc 0 T ∩ reading s x ⁻¹' F) → (C.card : ℝ) < γ * T := by
  filter_upwards [occupation_upper s hF x hγ] with T hT C hdisj hin
  have h := commits_le_occupation s x hd.le C hdisj hin
  nlinarith

/-- **THEOREM** (commits of `M` oscillators are exponentially rare). Let the cut be nonempty with
`M` oscillators, `0 < η`, and dwell `0 < d`. For any `γ` with `min 1 (2η/π) ^ (M - 1) < γ d`,
eventually every record of commits (alignment to a common phase within `η`, held for `d`) in
`(0, T]` has fewer than `γ T` commits. The mean label between commits is therefore at least
`d / min 1 (2η/π) ^ (M - 1)`. -/
theorem aligned_commit_rate {η : ℝ} (hη : 0 ≤ η) (hs : s.Nonempty) (x : PrimeTorus) {d γ : ℝ}
    (hd : 0 < d) (hγ : min 1 (2 * η / Real.pi) ^ (s.card - 1) < γ * d) :
    ∀ᶠ T in atTop, ∀ C : Finset ℝ, (C : Set ℝ).PairwiseDisjoint (fun a => Ico a (a + d)) →
      (∀ a ∈ C, Ico a (a + d) ⊆ Ioc 0 T ∩ reading s x ⁻¹' aligned s η) →
        (C.card : ℝ) < γ * T := by
  obtain ⟨p, hp⟩ := hs
  let p₀ : s := ⟨p, hp⟩
  filter_upwards [commit_rate_upper s (isClosed_tube s (2 * η) p₀) x hd
    (by rw [cutHaar_tube_toReal s (by positivity)]; exact hγ)] with T hT C hdisj hin
  exact hT C hdisj fun a ha => (hin a ha).trans
    (inter_subset_inter_right _ (preimage_mono (aligned_subset_tube s η p₀)))

/-! ### Two counts of one assembly -/

theorem logWidth_nonneg : 0 ≤ logWidth s :=
  Finset.sum_nonneg fun p _ => Real.log_nonneg (by exact_mod_cast p.property.one_le)

theorem logWidth_pos (hs : s.Nonempty) : 0 < logWidth s :=
  Finset.sum_pos (fun p _ => Real.log_pos (by exact_mod_cast p.property.one_lt)) hs

/-- Labels at and after the state `x` of the whole. -/
abbrev Label := Set.Ici (0 : ℝ)

/-- The assembly's inside count: the turns completed by its `M` oscillators, together, from
label `0` to label `t`. Oscillator `p` turns `log p / 2π` times per unit label. -/
def insideCount : TickCount Label where
  count t := t.1 * logWidth s / (2 * Real.pi)
  mono a b h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 h) (logWidth_nonneg s)) (by positivity)

/-- The commit count: the label length in `(0, t]` along which the cut's reading lies in the
acceptance set `A`. It is what a downstream reader registers of the assembly. -/
def commitCount (A : Set (Cut s)) (x : PrimeTorus) : TickCount Label :=
  ⟨fun t => occupation s A x t.1, fun _ _ h => occupation_mono s A x (Subtype.coe_le_coe.2 h)⟩

theorem insideCount_unending (hs : s.Nonempty) : (insideCount s).Unending := by
  intro K
  have hL := logWidth_pos s hs
  refine ⟨⟨(|K| + 1) * (2 * Real.pi) / logWidth s, by
    change (0 : ℝ) ≤ _; positivity⟩, ?_⟩
  change K < (|K| + 1) * (2 * Real.pi) / logWidth s * logWidth s / (2 * Real.pi)
  rw [div_mul_cancel₀ _ hL.ne', mul_div_cancel_right₀ _ (by positivity)]
  linarith [le_abs_self K]

/-- **THEOREM**. If the acceptance set contains a nonempty open set, the commit count is
unending: from every state of the whole, commits never stop. -/
theorem commitCount_unending {A U : Set (Cut s)} (hU : IsOpen U) (hne : U.Nonempty)
    (hUA : U ⊆ A) (x : PrimeTorus) : (commitCount s A x).Unending := by
  have hpos : 0 < (cutHaar s U).toReal :=
    ENNReal.toReal_pos (hU.measure_pos _ hne).ne' (measure_ne_top _ _)
  intro K
  obtain ⟨T, ⟨hT, hK⟩, hT0⟩ := (((occupation_lower s hU x (half_lt_self hpos)).and
    (eventually_gt_atTop (|K| / ((cutHaar s U).toReal / 2)))).and (eventually_ge_atTop 0)).exists
  refine ⟨⟨T, hT0⟩, ?_⟩
  change K < occupation s A x T
  have h1 : |K| < (cutHaar s U).toReal / 2 * T := by
    rwa [div_lt_iff₀ (by positivity), mul_comm] at hK
  linarith [le_abs_self K, occupation_mono_set s hUA x T]

/-- **THEOREM** (between commits). On a stretch of label where the reading never lies in the
acceptance set, the commit count does not advance while the inside count advances by
`(b - a) · L / 2π`, `L = ∑ log p`. -/
theorem between_commits {A : Set (Cut s)} (x : PrimeTorus) {a b : Label} (hab : a ≤ b)
    (hfree : ∀ σ ∈ Ioc a.1 b.1, reading s x σ ∉ A) :
    (commitCount s A x).elapsed a b = 0 ∧
      (insideCount s).elapsed a b = (b.1 - a.1) * logWidth s / (2 * Real.pi) := by
  refine ⟨?_, by simp only [TickCount.elapsed, insideCount]; ring⟩
  have hle : occupation s A x b.1 ≤ occupation s A x a.1 := by
    refine ENNReal.toReal_mono (occ_ne_top s A x a.1) (measure_mono ?_)
    rintro σ ⟨⟨h0, hb⟩, hσ⟩
    refine ⟨⟨h0, ?_⟩, hσ⟩
    by_contra h
    exact hfree σ ⟨lt_of_not_ge h, hb⟩ hσ
  have := occupation_mono s A x (Subtype.coe_le_coe.2 hab)
  simp only [TickCount.elapsed, commitCount]
  linarith

/-- **THEOREM**. If some nonempty open set of readings misses the acceptance set, then from
every state of the whole there is a stretch of label, starting at or after `0`, with no
commit. -/
theorem exists_commit_free {A V : Set (Cut s)} (hV : IsOpen V) (hne : V.Nonempty)
    (hVA : Disjoint V A) (x : PrimeTorus) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ ∀ σ ∈ Ioc a b, reading s x σ ∉ A := by
  let V' := (fun z : Cut s => proj s x + z) ⁻¹' V
  have hV' : IsOpen V' := hV.preimage (continuous_const.add continuous_id)
  have hne' : V'.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y - proj s x, by simpa [V'] using hy⟩
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := (dense_primeFlow_projection s 0).exists_mem_open hV' hne'
  have hmem : reading s x t ∈ V := hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hV.preimage (continuous_reading s x)) t hmem
  refine ⟨t, t + δ / 2, ht, by linarith, fun σ hσ hA => ?_⟩
  have hσV : reading s x σ ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hσ.1])]
    linarith [hσ.2])
  exact Set.disjoint_left.1 hVA hσV hA

/-- **THEOREM** (the inside and commit counts share no clock). For a nonempty cut and an
acceptance set missing some nonempty open set of readings, no positive constant bounds the
commit count's advance below by the inside count's over every stretch of label. -/
theorem no_shared_clock_commit (hs : s.Nonempty) {A V : Set (Cut s)} (hV : IsOpen V)
    (hne : V.Nonempty) (hVA : Disjoint V A) (x : PrimeTorus) :
    ¬ (insideCount s).SharedClock (commitCount s A x) := by
  rintro ⟨c, C, hc, -, h⟩
  obtain ⟨a, b, ha, hab, hfree⟩ := exists_commit_free s hV hne hVA x
  let a' : Label := ⟨a, ha⟩
  let b' : Label := ⟨b, ha.trans hab.le⟩
  have hab' : a' ≤ b' := Subtype.coe_le_coe.1 hab.le
  obtain ⟨h0, hin⟩ := between_commits s x hab' hfree
  have hlo := (h a' b' hab').1
  rw [h0, hin] at hlo
  have : 0 < (b - a) * logWidth s / (2 * Real.pi) :=
    div_pos (mul_pos (by linarith) (logWidth_pos s hs)) (by positivity)
  change c * ((b - a) * logWidth s / (2 * Real.pi)) ≤ 0 at hlo
  nlinarith

/-- **THEOREM** (inside turns per committed label). Let `0 < η` and let the acceptance set be
alignment with `p₀` within `η`. The ratio of the inside count to the commit count converges to
`(L / 2π) / min 1 (η/π) ^ (M - 1)`. -/
theorem inside_per_commit {η : ℝ} (hη : 0 < η) (p₀ : s) (x : PrimeTorus) :
    Tendsto (fun t : Label => (insideCount s).count t / (commitCount s (tube s η p₀) x).count t)
      atTop (𝓝 (logWidth s / (2 * Real.pi) / min 1 (η / Real.pi) ^ (s.card - 1))) := by
  have hpos : 0 < min 1 (η / Real.pi) ^ (s.card - 1) :=
    pow_pos (lt_min one_pos (div_pos hη Real.pi_pos)) _
  have h := ((tendsto_const_nhds (x := logWidth s / (2 * Real.pi))).div (tube_rate s hη p₀ x)
    hpos.ne').congr fun T => (show logWidth s / (2 * Real.pi) /
      (occupation s (tube s η p₀) x T / T) = T * logWidth s / (2 * Real.pi) /
        occupation s (tube s η p₀) x T by rw [div_div_eq_mul_div]; ring)
  exact (tendsto_comp_val_Ici_atTop (f := fun T : ℝ => T * logWidth s / (2 * Real.pi) /
    occupation s (tube s η p₀) x T)).2 h

private theorem norm_pi : ‖(Real.pi : Phase)‖ = Real.pi := by
  convert AddCircle.norm_half_period_eq (2 * Real.pi) using 1 <;>
    simp [abs_of_pos Real.pi_pos]

/-- **THEOREM** (the commit law as two counts). Let the cut have at least two oscillators,
`M` in all, let `0 < η < π`, and let a commit be alignment with `p₀` within `η`. From every
state of the whole: the inside count is unending; the commit count is unending; they share no
clock; and the ratio of inside count to commit count converges to `(L/2π) / (η/π)^(M-1)`. -/
theorem commit_two_clocks (hs : 2 ≤ s.card) {η : ℝ} (hη : 0 < η) (hηπ : η < Real.pi) (p₀ : s)
    (x : PrimeTorus) :
    (insideCount s).Unending ∧ (commitCount s (tube s η p₀) x).Unending ∧
      ¬ (insideCount s).SharedClock (commitCount s (tube s η p₀) x) ∧
      Tendsto (fun t : Label =>
          (insideCount s).count t / (commitCount s (tube s η p₀) x).count t)
        atTop (𝓝 (logWidth s / (2 * Real.pi) / (η / Real.pi) ^ (s.card - 1))) := by
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  have hmin : min 1 (η / Real.pi) = η / Real.pi :=
    min_eq_right ((div_le_one Real.pi_pos).2 hηπ.le)
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : s, p₁ ≠ p₀ := by
    by_contra h
    push Not at h
    have : Fintype.card s ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
    rw [Fintype.card_coe] at this
    omega
  let V : Set (Cut s) := {y | η < dist (y p₁) (y p₀)}
  have hV : IsOpen V := isOpen_lt continuous_const ((continuous_apply p₁).dist (continuous_apply p₀))
  have hVne : V.Nonempty := by
    refine ⟨fun p => if p = p₀ then 0 else (Real.pi : Phase), ?_⟩
    change η < dist (if p₁ = p₀ then (0 : Phase) else (Real.pi : Phase))
      (if p₀ = p₀ then 0 else (Real.pi : Phase))
    simpa [hp₁, dist_zero_right, norm_pi] using hηπ
  have hVA : Disjoint V (tube s η p₀) :=
    Set.disjoint_left.2 fun y hy ht => (lt_irrefl _ (hy.trans_le (ht p₁)))
  refine ⟨insideCount_unending s hne, commitCount_unending s (isOpen_openTube s η p₀)
    ⟨0, fun p => by simpa [openTube] using hη⟩
    (show openTube s η p₀ ⊆ tube s η p₀ from fun y hy p => (hy p).le) x,
    no_shared_clock_commit s hne hV hVne hVA x, ?_⟩
  simpa only [hmin] using inside_per_commit s hη p₀ x

/-! ### What the first-opposite bound measures: the cut never mixes, and some combination
decorrelates only after a time exponential in the number read -/

/-- **THEOREM**. A single reading of a nonempty cut has Haar measure zero. -/
theorem cutHaar_singleton (hs : s.Nonempty) (y : Cut s) : cutHaar s {y} = 0 := by
  obtain ⟨p, hp⟩ := hs
  rw [show ({y} : Set (Cut s)) = Set.pi univ fun q => Metric.closedBall (y q) 0 by
    ext z; simp [funext_iff], cutHaar, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨p, hp⟩) (by rw [haar_closedBall]; simp)

/-- **THEOREM** (the cut never mixes). From a definite state of the whole, the law of the cut's
reading at every label is a point mass, singular to the Haar measure. Its total-variation
distance to the Haar measure is `1` at every label, so a mixing time defined by that distance
does not exist, while the occupation laws above hold from every state. -/
theorem reading_law_singular (hs : s.Nonempty) (x : PrimeTorus) (t : ℝ) :
    Measure.dirac (reading s x t) ⟂ₘ cutHaar s :=
  ⟨{reading s x t}ᶜ, (measurableSet_singleton _).compl, by simp,
    by rw [compl_compl]; exact cutHaar_singleton s hs _⟩

private theorem combinationPhase_add (k : Nat.Primes →₀ ℤ) (x y : PrimeTorus) :
    combinationPhase k (x + y) = combinationPhase k x + combinationPhase k y := by
  simp only [combinationPhase, Finsupp.sum, Pi.add_apply, smul_add, Finset.sum_add_distrib]

private theorem combinationPhase_primeFlow (k : Nat.Primes →₀ ℤ) (t : ℝ) :
    combinationPhase k (primeFlow t) = ((t * frequency k : ℝ) : Phase) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))
  change _ = q (t * frequency k)
  simp only [frequency_eq_sum, Finsupp.sum, Finset.mul_sum, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro p _
  change k p • ((t * Real.log (p.val : ℝ) : ℝ) : Phase) = ((t * _ : ℝ) : Phase)
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  congr 1
  ring

/-- **THEOREM** (a slow combination of the cut). Let `q > 0` and let the cut `s` have at least
`8q` oscillators, `L = ∑ log p`. Some signed unit combination `k` of at least `q` of them has
nonzero frequency at most `L / 2^q`. Its phase moves by at most `|t| L / 2^q` over any label
length `t`, from every state; from phase zero it first reaches the antipode at `π / |freq k|`,
which is at least `π 2^q / L`. -/
theorem slow_combination {q : ℕ} (hq : 0 < q) (hn : 8 * q ≤ s.card) :
    ∃ k : Nat.Primes →₀ ℤ, k.support ⊆ s ∧ q ≤ k.support.card ∧ (∀ p, (k p).natAbs ≤ 1) ∧
      frequency k ≠ 0 ∧ |frequency k| ≤ logWidth s / 2 ^ q ∧
      IsLeast (oppositeVisits (frequency k) 0) (Real.pi / |frequency k|) ∧
      Real.pi * 2 ^ q / logWidth s ≤ Real.pi / |frequency k| ∧
      ∀ (x : PrimeTorus) (t : ℝ),
        dist (combinationPhase k (x + primeFlow t)) (combinationPhase k x) ≤
          |t| * (logWidth s / 2 ^ q) := by
  obtain ⟨k, hks, hkq, hku, hb⟩ :=
    exists_exponential_firstOpposite s hq hn (le_refl (0 : ℝ)) Real.pi_pos
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hkq
    omega
  have hw := frequency_ne_zero hk
  have hleast := firstOpposite_isLeast hw (le_refl (0 : ℝ)) Real.pi_pos
  rw [hleast.csInf_eq, sub_zero] at hb
  rw [sub_zero] at hleast
  have hL : 0 < logWidth s := logWidth_pos s (Finset.card_pos.1 (by omega))
  have hwpos := abs_pos.2 hw
  have h2 : (0 : ℝ) < 2 ^ q := by positivity
  have hfreq : |frequency k| ≤ logWidth s / 2 ^ q := by
    rw [div_le_div_iff₀ hL hwpos] at hb
    rw [le_div_iff₀ h2]
    nlinarith [Real.pi_pos]
  refine ⟨k, hks, hkq, hku, hw, hfreq, hleast, hb, fun x t => ?_⟩
  rw [combinationPhase_add, combinationPhase_primeFlow, dist_self_add_left]
  calc ‖((t * frequency k : ℝ) : Phase)‖ ≤ ‖t * frequency k‖ := QuotientAddGroup.norm_mk_le_norm
    _ = |t| * |frequency k| := by rw [Real.norm_eq_abs, abs_mul]
    _ ≤ |t| * (logWidth s / 2 ^ q) := mul_le_mul_of_nonneg_left hfreq (abs_nonneg t)


/-! ### A commit as a threshold registration (`SharedEvent`) -/

/-- The unit signal of a phase. -/
def signal (z : Phase) : ℂ := (AddCircle.toCircle z : ℂ)

theorem norm_signal (z : Phase) : ‖signal z‖ = 1 := by simp [signal]

theorem signal_add (a b : Phase) : signal (a + b) = signal a * signal b := by
  simp [signal, AddCircle.toCircle_add]

theorem signal_neg (a : Phase) : signal (-a) = (starRingEnd ℂ) (signal a) := by
  simp only [signal, AddCircle.toCircle_neg]
  exact Circle.coe_inv_eq_conj _

/-- The real part of a unit signal is the cosine of the phase's distance from zero. -/
theorem re_signal (z : Phase) : (signal z).re = Real.cos ‖z‖ := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    have hx : signal (x : Phase) = Complex.exp (x * Complex.I) := by
      simp only [signal, AddCircle.toCircle_apply_mk, Circle.coe_exp]
      congr 2
      field_simp
    rw [hx, Complex.exp_ofReal_mul_I_re, show ((x : Phase)) = ((x : ℝ) : AddCircle (2 * Real.pi)) from rfl,
      AddCircle.norm_eq, Real.cos_abs]
    exact (Real.cos_sub_int_mul_two_pi x _).symm

/-- The amplitude of the cut's summed signal. -/
def amplitude (y : Cut s) : ℝ := ‖∑ p, signal (y p)‖

/-- The threshold registration of `SharedEvent`: the energy of the normalized sum mode,
`‖∑ signal‖² / M`, is at least `θ`. -/
def thresholdSet (θ : ℝ) : Set (Cut s) := {y | θ ≤ amplitude s y ^ 2 / s.card}

theorem continuous_signal : Continuous signal :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle)

theorem isClosed_thresholdSet (θ : ℝ) : IsClosed (thresholdSet s θ) :=
  isClosed_le continuous_const (((continuous_finsetSum _ fun p _ =>
    continuous_signal.comp (continuous_apply p)).norm.pow 2).div_const _)

private theorem amplitude_rotate (y : Cut s) (c : Phase) :
    amplitude s y = ‖∑ p, signal (y p - c)‖ := by
  have h : ∑ p, signal (y p - c) = signal (-c) * ∑ p, signal (y p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [sub_eq_add_neg, signal_add, mul_comm]
  rw [h, norm_mul, norm_signal, one_mul, amplitude]

/-- **THEOREM** (alignment fires the threshold). If every oscillator lies within `η ≤ π` of a
common phase, the summed amplitude is at least `M cos η`. -/
theorem amplitude_ge_of_aligned {η : ℝ} (hη : η ≤ Real.pi) {y : Cut s} (hy : y ∈ aligned s η) :
    s.card * Real.cos η ≤ amplitude s y := by
  obtain ⟨c, hc⟩ := hy
  rw [amplitude_rotate s y c]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have : ∀ p ∈ (Finset.univ : Finset s), Real.cos η ≤ (signal (y p - c)).re := by
    intro p _
    rw [re_signal, ← dist_eq_norm]
    exact Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg hη (hc p)
  calc (s.card : ℝ) * Real.cos η = ∑ _p : s, Real.cos η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum this

/-- **THEOREM** (the threshold forces alignment). If the summed amplitude is at least
`(M - 1) + c₀` with `0 < c₀`, every oscillator lies within `arccos c₀` of one common phase (the
phase of the sum). -/
theorem aligned_of_amplitude_ge {c₀ : ℝ} (hc₀ : 0 < c₀) {y : Cut s}
    (hy : (s.card - 1 : ℝ) + c₀ ≤ amplitude s y) : y ∈ aligned s (Real.arccos c₀) := by
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · exact ⟨0, fun p => absurd (Finset.card_pos.2 ⟨p.1, p.2⟩) (by omega)⟩
  set S := ∑ p, signal (y p)
  have hS : 0 < ‖S‖ := by
    have : (1 : ℝ) ≤ s.card := by exact_mod_cast h0
    change _ ≤ ‖S‖ at hy
    linarith
  -- the phase of the sum
  let w : Circle := ⟨S / ‖S‖, by
    simp [Submonoid.unitSphere, hS.ne']⟩
  obtain ⟨c, hc⟩ := (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').surjective w
  rw [AddCircle.homeomorphCircle_apply] at hc
  refine ⟨c, fun q => ?_⟩
  -- each term of `∑ Re (signal (y p - c))` is at most one, and the sum is `‖S‖`
  have hsum : ∑ p, (signal (y p - c)).re = ‖S‖ := by
    have : ∑ p, signal (y p - c) = (starRingEnd ℂ) (signal c) * S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [sub_eq_add_neg, signal_add, signal_neg, mul_comm]
    rw [← Complex.re_sum, this]
    have hw : signal c = S / ‖S‖ := by rw [signal, hc]
    rw [hw, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    rw [show ((‖S‖ ^ 2 : ℝ) : ℂ) / (‖S‖ : ℂ) = ((‖S‖ : ℝ) : ℂ) by
      rw [← Complex.ofReal_div]; congr 1; field_simp]
    exact Complex.ofReal_re _
  have hle : ∀ p, (signal (y p - c)).re ≤ 1 := fun p =>
    (Complex.re_le_norm _).trans (norm_signal _).le
  have hq : (s.card - 1 : ℝ) + c₀ ≤ (s.card - 1 : ℝ) + (signal (y q - c)).re := by
    have hrest : ∑ p ∈ Finset.univ.erase q, (signal (y p - c)).re ≤ (s.card - 1 : ℝ) := by
      calc _ ≤ ∑ _p ∈ Finset.univ.erase q, (1 : ℝ) := Finset.sum_le_sum fun p _ => hle p
        _ = (s.card - 1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_sub (Finset.card_pos.2
              ⟨q.val, q.property⟩)]
          simp
    have := Finset.add_sum_erase Finset.univ (fun p => (signal (y p - c)).re) (Finset.mem_univ q)
    change _ ≤ ‖S‖ at hy
    linarith
  have hcos : c₀ ≤ Real.cos (dist (y q) c) := by
    rw [dist_eq_norm, ← re_signal]; linarith
  have hπ : dist (y q) c ≤ Real.pi := by
    rw [dist_eq_norm]
    have := AddCircle.norm_le_half_period (2 * Real.pi) (x := y q - c) Real.two_pi_pos.ne'
    rwa [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero] at this
  calc dist (y q) c = Real.arccos (Real.cos (dist (y q) c)) :=
        (Real.arccos_cos dist_nonneg hπ).symm
    _ ≤ Real.arccos c₀ := Real.arccos_le_arccos hcos

theorem amplitude_nonneg (y : Cut s) : 0 ≤ amplitude s y := norm_nonneg _

/-- The `SharedEvent` port energy of the cut's signals, in any order, is `amplitude² / M`. -/
theorem portN_eq (y : Cut s) :
    SharedEvent.portN (fun i : Fin s.card => signal (y (s.equivFin.symm i))) =
      amplitude s y ^ 2 / s.card := by
  rw [SharedEvent.portN, amplitude, Equiv.sum_comp s.equivFin.symm (fun p => signal (y p))]

/-- **THEOREM** (alignment within `η ≤ π/2` passes the threshold `M cos² η`). -/
theorem aligned_subset_threshold {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ Real.pi / 2) :
    aligned s η ⊆ thresholdSet s (s.card * Real.cos η ^ 2) := by
  intro y hy
  have hc : 0 ≤ Real.cos η := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hη⟩
  have h := amplitude_ge_of_aligned s (by linarith [Real.pi_pos]) hy
  change s.card * Real.cos η ^ 2 ≤ amplitude s y ^ 2 / s.card
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · simp [h0]
  have hM : (0 : ℝ) < s.card := by exact_mod_cast h0
  rw [le_div_iff₀ hM]
  have := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

/-- **THEOREM** (the threshold forces alignment). For `θ` with `M - 1 < √(θ M)`, every reading
passing the threshold has all `M` oscillators within `arccos (√(θ M) - (M - 1))` of a common
phase. -/
theorem threshold_subset_aligned {θ : ℝ} (hθ : (s.card - 1 : ℝ) < Real.sqrt (θ * s.card)) :
    thresholdSet s θ ⊆ aligned s (Real.arccos (Real.sqrt (θ * s.card) - (s.card - 1))) := by
  intro y hy
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · exact ⟨0, fun p => absurd (Finset.card_pos.2 ⟨p.1, p.2⟩) (by omega)⟩
  refine aligned_of_amplitude_ge s (by linarith) ?_
  have hM : (0 : ℝ) < s.card := by exact_mod_cast h0
  change θ ≤ amplitude s y ^ 2 / s.card at hy
  rw [le_div_iff₀ hM] at hy
  have : Real.sqrt (θ * s.card) ≤ amplitude s y :=
    Real.sqrt_le_iff.2 ⟨amplitude_nonneg s y, by nlinarith⟩
  linarith

/-- **THEOREM** (the commit law for threshold registration). Let the cut have `M ≥ 1`
oscillators and let `θ` lie in the window of `SharedEvent.order_registration_iff`,
`(M - 1)²/M < θ ≤ M`: the port registers the full aligned population and rejects every proper
subset. Put `c₀ = √(θ M) - (M - 1) > 0` and `η = arccos c₀`. Then every reading that passes the
threshold is aligned within `η`, and for dwell `0 < d` and any `γ` with
`min 1 (2η/π) ^ (M - 1) < γ d`, eventually every record of threshold commits in `(0, T]` has
fewer than `γ T` commits. -/
theorem threshold_commit_law (hs : s.Nonempty) {θ : ℝ}
    (hlo : SharedEvent.subsetCeiling s.card < θ) (hhi : θ ≤ s.card) (x : PrimeTorus)
    {d γ : ℝ} (hd : 0 < d)
    (hγ : min 1 (2 * Real.arccos (Real.sqrt (θ * s.card) - (s.card - 1)) / Real.pi) ^
      (s.card - 1) < γ * d) :
    SharedEvent.OrderRegistration s.card θ ∧
      (s.card - 1 : ℝ) < Real.sqrt (θ * s.card) ∧
      thresholdSet s θ ⊆ aligned s (Real.arccos (Real.sqrt (θ * s.card) - (s.card - 1))) ∧
      ∀ᶠ T in atTop, ∀ C : Finset ℝ, (C : Set ℝ).PairwiseDisjoint (fun a => Ico a (a + d)) →
        (∀ a ∈ C, Ico a (a + d) ⊆ Ioc 0 T ∩ reading s x ⁻¹' thresholdSet s θ) →
          (C.card : ℝ) < γ * T := by
  have hM : 0 < s.card := Finset.card_pos.2 hs
  have hMr : (0 : ℝ) < s.card := by exact_mod_cast hM
  have hsq : (s.card - 1 : ℝ) < Real.sqrt (θ * s.card) := by
    have h1 : (0 : ℝ) ≤ s.card - 1 := by
      have : (1 : ℝ) ≤ s.card := by exact_mod_cast hM
      linarith
    rw [SharedEvent.subsetCeiling, div_lt_iff₀ hMr] at hlo
    exact Real.lt_sqrt h1 |>.2 hlo
  have hsub := threshold_subset_aligned s hsq
  refine ⟨SharedEvent.order_registration hM hlo hhi, hsq, hsub, ?_⟩
  obtain ⟨p, hp⟩ := hs
  let p₀ : s := ⟨p, hp⟩
  set η := Real.arccos (Real.sqrt (θ * s.card) - (s.card - 1))
  have hη : 0 ≤ η := Real.arccos_nonneg _
  have hF : (cutHaar s (thresholdSet s θ)).toReal < γ * d := by
    refine lt_of_le_of_lt ?_ hγ
    rw [← cutHaar_tube_toReal s (by positivity) p₀]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (hsub.trans (aligned_subset_tube s η p₀)))
  exact commit_rate_upper s (isClosed_thresholdSet s θ) x hd hF

end

end Unification.CommitLaw

#print axioms Unification.CommitLaw.map_proj_primeHaar
#print axioms Unification.CommitLaw.haar_closedBall
#print axioms Unification.CommitLaw.map_shear
#print axioms Unification.CommitLaw.cutHaar_tube
#print axioms Unification.CommitLaw.cutHaar_aligned
#print axioms Unification.CommitLaw.tendsto_avg
#print axioms Unification.CommitLaw.occupation_upper
#print axioms Unification.CommitLaw.occupation_add_compl
#print axioms Unification.CommitLaw.occupation_lower
#print axioms Unification.CommitLaw.tube_rate
#print axioms Unification.CommitLaw.aligned_rate
#print axioms Unification.CommitLaw.commits_le_occupation
#print axioms Unification.CommitLaw.commit_rate_upper
#print axioms Unification.CommitLaw.aligned_commit_rate
#print axioms Unification.CommitLaw.insideCount_unending
#print axioms Unification.CommitLaw.commitCount_unending
#print axioms Unification.CommitLaw.between_commits
#print axioms Unification.CommitLaw.exists_commit_free
#print axioms Unification.CommitLaw.no_shared_clock_commit
#print axioms Unification.CommitLaw.inside_per_commit
#print axioms Unification.CommitLaw.commit_two_clocks
#print axioms Unification.CommitLaw.cutHaar_singleton
#print axioms Unification.CommitLaw.reading_law_singular
#print axioms Unification.CommitLaw.slow_combination
#print axioms Unification.CommitLaw.norm_signal
#print axioms Unification.CommitLaw.signal_add
#print axioms Unification.CommitLaw.signal_neg
#print axioms Unification.CommitLaw.re_signal
#print axioms Unification.CommitLaw.continuous_signal
#print axioms Unification.CommitLaw.isClosed_thresholdSet
#print axioms Unification.CommitLaw.amplitude_ge_of_aligned
#print axioms Unification.CommitLaw.aligned_of_amplitude_ge
#print axioms Unification.CommitLaw.amplitude_nonneg
#print axioms Unification.CommitLaw.portN_eq
#print axioms Unification.CommitLaw.aligned_subset_threshold
#print axioms Unification.CommitLaw.threshold_subset_aligned
#print axioms Unification.CommitLaw.threshold_commit_law
