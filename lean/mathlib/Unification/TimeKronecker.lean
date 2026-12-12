import Unification.TimeInfiniteD
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# How often one time line visits a box of prime phases

For a finite prime set `s`, the time density of visits to any open box of angular
radius `ε > 0` is `min(1, ε/π) ^ s.card`. Visits have bounded gaps.

A visit means every `t log p` is within `ε` of its target `θ p` modulo `2π`.
The fraction of time in `(0,T]` spent in the box converges to its normalized Haar
volume. This is one for the empty family or for `ε ≥ π`.

Continuous functions between indicators of nested boxes transfer uniform convergence
of Haar averages from `TimeInfiniteD.primeFlow_uniform_haar` to these time fractions.
Consequently every interval of some fixed positive length contains a visit. The proof
gives no numerical bound for this length.
-/

namespace Unification.TimeKronecker

open TimeInfiniteD TimeLineHull MeasureTheory Filter Set Metric
open scoped Topology

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The chosen prime circles, with the maximum of the angular distances. -/
abbrev Torus (s : Finset Nat.Primes) := ↥s → Phase

/-- Product of the probability Haar measures on the selected circles. -/
abbrev torusMeasure (s : Finset Nat.Primes) : Measure (Torus s) :=
  Measure.pi fun _ : ↥s => AddCircle.haarAddCircle

variable {s : Finset Nat.Primes}

/-- Times of simultaneous strict approximation modulo `2π`. -/
def visits (θ : Torus s) (ε : ℝ) : Set ℝ :=
  {t | ∀ p : ↥s, dist (primeFlow t p) (θ p) < ε}

private def project (s : Finset Nat.Primes) : PrimeTorus →+ Torus s where
  toFun x p := x p
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma continuous_project (s : Finset Nat.Primes) : Continuous (project s) :=
  continuous_pi fun p => continuous_apply p.val

private lemma project_preserves (s : Finset Nat.Primes) :
    MeasurePreserving (project s) primeHaar (torusMeasure s) := by
  refine AddMonoidHom.measurePreserving (continuous_project s) ?_ (by simp)
  intro x
  exact ⟨fun p => if h : p ∈ s then x ⟨p, h⟩ else 0, funext fun p => dite_eq_left p.property⟩

private lemma arc_volume (x : Phase) {r : ℝ} (hr : 0 ≤ r) :
    AddCircle.haarAddCircle.real (closedBall x r) = min 1 (r / Real.pi) := by
  have h := congrArg ENNReal.toReal (AddCircle.volume_closedBall (2 * Real.pi) (x := x) r)
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (le_min Real.two_pi_pos.le (by positivity))] at h
  apply mul_left_cancel₀ Real.two_pi_pos.ne'
  rw [measureReal_def, h, mul_min_of_nonneg _ _ Real.two_pi_pos.le, mul_one,
    mul_assoc, mul_div_cancel₀ _ Real.pi_pos.ne']

private lemma closedBox_volume (θ : Torus s) {r : ℝ} (hr : 0 ≤ r) :
    (torusMeasure s).real (closedBall θ r) = min 1 (r / Real.pi) ^ s.card := by
  rw [measureReal_def, torusMeasure, Measure.pi_closedBall _ θ hr, ENNReal.toReal_prod]
  simp only [← measureReal_def, arc_volume _ hr, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe]

/-- The normalized volume of a strict angular box, also at and beyond the antipodal radius. -/
theorem box_volume (θ : Torus s) {ε : ℝ} (hε : 0 < ε) :
    (torusMeasure s).real (ball θ ε) = min 1 (ε / Real.pi) ^ s.card := by
  apply le_antisymm
  · rw [← closedBox_volume θ hε.le]
    exact measureReal_mono ball_subset_closedBall
  have h : Continuous (fun r : ℝ => min 1 (r / Real.pi) ^ s.card) := by fun_prop
  refine le_of_tendsto (h.continuousWithinAt (x := ε) (s := Iio ε)) ?_
  filter_upwards [Ioo_mem_nhdsLT hε] with r hr
  rw [← closedBox_volume θ hr.1.le]
  exact measureReal_mono (closedBall_subset_ball hr.2)

/-- A single continuous function sandwiches the two masses for every finite measure. -/
private lemma box_bump (θ : Torus s) {r R : ℝ} (h : r < R) :
    ∃ f : C(Torus s, ℝ), ∀ μ : Measure (Torus s), IsFiniteMeasure μ →
      μ.real (closedBall θ r) ≤ ∫ y, f y ∂μ ∧ (∫ y, f y ∂μ) ≤ μ.real (ball θ R) := by
  obtain ⟨f, hzero, hone, hb⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_ball (x := θ) (ε := R)).isClosed_compl (isClosed_closedBall (x := θ) (ε := r))
    (disjoint_compl_left.mono_right (closedBall_subset_ball h))
  refine ⟨f, ?_⟩
  intro μ hμ
  have hf : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_indicator_one measurableSet_closedBall, ← integral_indicator_one measurableSet_ball]
  constructor
  · refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_closedBall) hf ?_
    intro y
    by_cases hy : y ∈ closedBall θ r
    · simp [hy, hone hy]
    · simpa [hy] using (hb y).1
  · refine integral_mono hf ((integrable_const (1 : ℝ)).indicator measurableSet_ball) ?_
    intro y
    by_cases hy : y ∈ ball θ R
    · simpa [hy] using (hb y).2
    · simp [hy, hzero hy]

/-- Distribution of the selected phases for a uniform time in `(0,T]`, starting at `x`.
Only positive lengths are used in the limit. -/
private def occupation (s : Finset Nat.Primes) (T : ℝ) (x : PrimeTorus) : Measure (Torus s) :=
  ENNReal.ofReal T⁻¹ • (volume.restrict (Ioc 0 T)).map (fun t => project s (x + primeFlow t))

private instance (T : ℝ) (x : PrimeTorus) : IsFiniteMeasure (occupation s T x) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

private lemma continuous_path (s : Finset Nat.Primes) (x : PrimeTorus) :
    Continuous (fun t => project s (x + primeFlow t)) := by
  have hc : Continuous primeFlow :=
    continuous_pi fun _ => (AddCircle.continuous_mk' _).comp (continuous_id.mul continuous_const)
  exact (continuous_project s).comp (continuous_const.add hc)

private lemma uniform_integral (f : C(Torus s, ℝ)) :
    TendstoUniformly (fun T x => ∫ y, f y ∂occupation s T x)
      (fun _ => ∫ y, f y ∂torusMeasure s) atTop := by
  let g : C(PrimeTorus, ℂ) := ⟨fun z => (f (project s z) : ℂ),
    Complex.continuous_ofReal.comp (f.continuous.comp (continuous_project s))⟩
  have hi : (∫ z, g z ∂primeHaar) = ((∫ y, f y ∂torusMeasure s : ℝ) : ℂ) := by
    rw [← (project_preserves s).map_eq, integral_map (continuous_project s).aemeasurable
      f.continuous.aestronglyMeasurable]
    exact integral_ofReal
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (primeFlow_uniform_haar g) δ hδ,
    eventually_gt_atTop (0 : ℝ)] with T h hT x
  have hx := h x
  rw [hi, show (fun t => g (x + primeFlow t)) =
    (fun t => (f (project s (x + primeFlow t)) : ℂ)) from rfl,
    TimeLineFourth.timeAvg_ofReal, Complex.isometry_ofReal.dist_eq] at hx
  rw [occupation, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le),
    integral_map (continuous_path s x).aemeasurable f.continuous.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le hT.le]
  exact hx

private lemma uniform_box (θ : Torus s) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformly (fun T x => (occupation s T x).real (ball θ ε))
      (fun _ => (torusMeasure s).real (ball θ ε)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  let V := fun r : ℝ => min 1 (r / Real.pi) ^ s.card
  have hV : Continuous V := by unfold V; fun_prop
  have hnear : V ⁻¹' ball (V ε) (δ / 2) ∈ 𝓝 ε :=
    (hV.tendsto ε) (ball_mem_nhds _ (half_pos hδ))
  obtain ⟨r, hr, hr'⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioo_mem_nhdsLT hε) (mem_nhdsWithin_of_mem_nhds hnear))
  obtain ⟨R, hR, hR'⟩ := Filter.nonempty_of_mem
    (inter_mem (self_mem_nhdsWithin : Ioi ε ∈ 𝓝[>] ε) (mem_nhdsWithin_of_mem_nhds hnear))
  obtain ⟨f, hf⟩ := box_bump θ hr.2
  obtain ⟨g, hg⟩ := box_bump θ (show ε < R from hR)
  have lo := (hf (torusMeasure s) inferInstance).1
  have hi := (hg (torusMeasure s) inferInstance).2
  rw [closedBox_volume θ hr.1.le] at lo
  rw [box_volume θ (hε.trans hR)] at hi
  filter_upwards [Metric.tendstoUniformly_iff.mp (uniform_integral f) _ (half_pos hδ),
    Metric.tendstoUniformly_iff.mp (uniform_integral g) _ (half_pos hδ)] with T h₁ h₂ x
  have hlo := (hf (occupation s T x) inferInstance).2
  have hhi : (occupation s T x).real (ball θ ε) ≤ ∫ y, g y ∂occupation s T x :=
    le_trans (measureReal_mono ball_subset_closedBall) (hg (occupation s T x) inferInstance).1
  rw [box_volume θ hε, Real.dist_eq, abs_lt]
  have hf' := abs_lt.mp ((Real.dist_eq _ _).symm.trans_lt (h₁ x))
  have hg' := abs_lt.mp ((Real.dist_eq _ _).symm.trans_lt (h₂ x))
  simp only [mem_preimage, mem_ball, Real.dist_eq, abs_lt, V] at hr' hR'
  exact ⟨by linarith only [hi, hhi, hg'.1, hR'.2], by linarith only [lo, hlo, hf'.2, hr'.1]⟩

/-- The fraction of time in `(0,T]` spent in the open box tends to its Haar probability. -/
theorem visit_density (θ : Torus s) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => volume.real (visits θ ε ∩ Ioc 0 T) / T) atTop
      (𝓝 ((torusMeasure s).real (ball θ ε))) := by
  refine ((uniform_box θ hε).tendsto_at 0).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [occupation, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le),
    map_measureReal_apply (continuous_path s 0).measurable measurableSet_ball,
    measureReal_restrict_apply' measurableSet_Ioc, div_eq_inv_mul]
  have he : (fun t => project s (0 + primeFlow t)) ⁻¹' ball θ ε = visits θ ε := by
    ext t
    rw [mem_preimage, zero_add, mem_ball, dist_pi_lt_iff hε]
    rfl
  rw [he]

/-- The lower density equals the product of the relative arc lengths and is positive. -/
theorem visit_lower_density (θ : Torus s) {ε : ℝ} (hε : 0 < ε) :
    liminf (fun T => volume.real (visits θ ε ∩ Ioc 0 T) / T) atTop =
      min 1 (ε / Real.pi) ^ s.card ∧ 0 < min 1 (ε / Real.pi) ^ s.card :=
  ⟨(visit_density θ hε).liminf_eq.trans (box_volume θ hε), by positivity⟩

/-- Some `L > 0` works for every real starting time `a`, with a visit in `(a, a+L]`. -/
theorem visits_relatively_dense (θ : Torus s) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, ∃ t ∈ Ioc a (a + L), t ∈ visits θ ε := by
  have hv : 0 < (torusMeasure s).real (ball θ ε) := by
    rw [box_volume θ hε]
    positivity
  obtain ⟨L, hL, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Metric.tendstoUniformly_iff.mp (uniform_box θ hε) _ hv)).exists
  refine ⟨L, hL, fun a => ?_⟩
  have hpos := h (primeFlow a)
  rw [Real.dist_eq, abs_lt] at hpos
  have hn : (occupation s L (primeFlow a)).real (ball θ ε) ≠ 0 := by linarith
  rw [occupation, measureReal_ennreal_smul_apply,
    map_measureReal_apply (continuous_path s (primeFlow a)).measurable measurableSet_ball,
    measureReal_restrict_apply' measurableSet_Ioc] at hn
  obtain ⟨u, hu, hu'⟩ := nonempty_of_measureReal_ne_zero (right_ne_zero_of_mul hn)
  refine ⟨a + u, ⟨lt_add_of_pos_right a hu'.1, add_le_add_right hu'.2 a⟩, ?_⟩
  rw [mem_preimage, mem_ball, dist_pi_lt_iff hε] at hu
  intro p
  rw [primeFlow, add_mul, AddCircle.coe_add]
  exact hu p

#print axioms box_volume
#print axioms visit_density
#print axioms visit_lower_density
#print axioms visits_relatively_dense

end

end Unification.TimeKronecker
