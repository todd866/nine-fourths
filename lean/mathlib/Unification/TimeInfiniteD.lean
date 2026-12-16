import Unification.TimeLineFourth
import Unification.CombinationTones
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The prime flow and first visits to the opposite phase

Finite-support characters separate points of the product of all prime circles. Their
time averages converge uniformly in the starting phase, giving Haar averages for every
continuous reading and density of every forward tail.

Let `q > 0` and let `s` be a finite set of at least `8q` primes. For `0 ≤ δ < π`,
a Hamming ball count gives a signed combination using at least `q` primes in `s`
whose first visit from phase zero to the closed arc of radius `δ` about `π` takes
at least `(π - δ) 2^q / L` time, where `L = ∑ p ∈ s, log p`. A lower bound on
linear forms for a fixed prime family gives a conditional upper bound on the same first visit.
-/

namespace Unification.TimeInfiniteD

open TimeLineHull MeasureTheory Filter Set
open scoped BigOperators Topology

noncomputable section

abbrev Phase := AddCircle (2 * Real.pi)
abbrev PrimeTorus := Nat.Primes → Phase

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- All prime clocks read at the same real time. -/
def primeFlow (t : ℝ) (p : Nat.Primes) : Phase := ↑(t * Real.log (p.val : ℝ))

private theorem continuous_flow : Continuous primeFlow :=
  continuous_pi fun _ => (AddCircle.continuous_mk' _).comp (continuous_id.mul continuous_const)

private theorem flow_add (a b : ℝ) : primeFlow (a + b) = primeFlow a + primeFlow b := by
  ext p
  simp only [primeFlow, add_mul, AddCircle.coe_add, Pi.add_apply]

/-- Signed angular frequency of a finite-support character. -/
abbrev frequency := CombinationTones.integerCombinationTone

/-- The shared combination tone has the original signed angular frequency formula. -/
theorem frequency_eq_sum (k : Nat.Primes →₀ ℤ) :
    frequency k = k.sum fun p z => (z : ℝ) * Real.log (p.val : ℝ) := rfl

theorem frequency_ne_zero {k : Nat.Primes →₀ ℤ} (hk : k ≠ 0) : frequency k ≠ 0 := by
  intro h
  apply hk
  apply CombinationTones.integerCombinationTone_injective
  change frequency k = frequency 0
  rw [h, frequency_eq_sum]
  simp

private def character (k : Nat.Primes →₀ ℤ) : C(PrimeTorus, ℂ) where
  toFun x := k.prod fun p z => ((AddCircle.toCircle (x p) : Circle) : ℂ) ^ z
  continuous_toFun := continuous_finsetProd _ fun p _ =>
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply p))).zpow₀
      (k p) (fun _ => Or.inl (Circle.coe_ne_zero _))

private theorem character_add (k l : Nat.Primes →₀ ℤ) : character (k + l) = character k * character l := by
  ext x
  exact Finsupp.prod_add_index' (by simp) (fun p a b => zpow_add₀ (Circle.coe_ne_zero _) a b)

private theorem character_translate (k : Nat.Primes →₀ ℤ) (x y : PrimeTorus) :
    character k (x + y) = character k x * character k y := by
  simp [character, Finsupp.prod, AddCircle.toCircle_add, mul_zpow, Finset.prod_mul_distrib]

private theorem character_norm (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) : ‖character k x‖ = 1 := by
  simp [character, Finsupp.prod, norm_prod, norm_zpow, Circle.norm_coe]

private theorem character_flow (k : Nat.Primes →₀ ℤ) (t : ℝ) :
    character k (primeFlow t) = Complex.exp (Complex.I * (frequency k * t)) := by
  change (∏ p ∈ k.support, _ ^ k p) = _
  simp_rw [primeFlow, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    div_self Real.two_pi_pos.ne', one_mul, ← Complex.exp_int_mul, ← Complex.exp_sum]
  congr 1
  simp only [frequency_eq_sum, Finsupp.sum, Finset.sum_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem span_characters :
    (Submodule.span ℂ (range character)).topologicalClosure = ⊤ := by
  classical
  let A : StarSubalgebra ℂ C(PrimeTorus, ℂ) := {
    toSubalgebra := Algebra.adjoin ℂ (range character)
    star_mem' := by
      change Algebra.adjoin ℂ (range character) ≤ star (Algebra.adjoin ℂ (range character))
      apply Algebra.adjoin_le
      rintro _ ⟨k, rfl⟩
      refine Algebra.subset_adjoin ⟨-k, ?_⟩
      ext x
      simp only [character, ContinuousMap.coe_mk, Finsupp.prod, Finsupp.support_neg,
        Finsupp.coe_neg, Pi.neg_apply, ContinuousMap.star_apply, star_prod, star_zpow₀]
      exact Finset.prod_congr rfl fun p _ => by
        have hinv : star ((AddCircle.toCircle (x p) : Circle) : ℂ) =
            ((AddCircle.toCircle (x p) : Circle) : ℂ)⁻¹ :=
          (Complex.inv_eq_conj (Circle.norm_coe _)).symm
        rw [hinv, inv_zpow, zpow_neg] }
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range character) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_) Submodule.subset_span
    · ext x
      simp [character]
    · rintro _ _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
      exact ⟨k + l, character_add k l⟩
  rw [← hspan]
  apply congr_arg (fun B : StarSubalgebra ℂ C(PrimeTorus, ℂ) => B.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A ?_)
  intro x y hxy
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hxy
  let k := Finsupp.single p (1 : ℤ)
  refine ⟨_, ⟨character k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
  intro he
  apply hp
  apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
  apply Circle.coe_inj.mp
  simpa [k, character, Finsupp.prod_single_index] using he

/-- Haar measure normalized on the whole compact product. -/
noncomputable def primeHaar : Measure PrimeTorus := Measure.addHaarMeasure ⊤

instance : IsProbabilityMeasure primeHaar := ⟨Measure.addHaarMeasure_self⟩
instance : Measure.IsAddHaarMeasure primeHaar := inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaarMeasure _))

section Invariant

variable (μ : Measure PrimeTorus)
variable (hinv : ∀ t, MeasurePreserving (fun x => primeFlow t + x) μ μ)

include hinv in
private theorem integral_character {k : Nat.Primes →₀ ℤ} (hk : k ≠ 0) :
    ∫ x, character k x ∂μ = 0 := by
  let a := primeFlow (Real.pi / frequency k)
  have ha : character k a = -1 := by
    rw [show a = _ from rfl, character_flow, ← Complex.ofReal_mul, show frequency k * (Real.pi / frequency k) = Real.pi by
      field_simp [frequency_ne_zero hk], mul_comm]
    exact Complex.exp_pi_mul_I
  have hp := hinv (Real.pi / frequency k)
  have h : (∫ x, character k (a + x) ∂μ) = ∫ x, character k x ∂μ := by
    conv_rhs => rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable (character k).continuous.aestronglyMeasurable).symm
  simp_rw [character_translate, ha, integral_const_mul] at h
  linear_combination -(1/2 : ℂ) * h

private def avg (f : C(PrimeTorus, ℂ)) (T : ℝ) (x : PrimeTorus) :=
  timeAvg (fun t => f (x + primeFlow t)) T

private theorem interval_int (f : C(PrimeTorus, ℂ)) (T : ℝ) (x : PrimeTorus) :
    IntervalIntegrable (fun t => f (x + primeFlow t)) volume 0 T :=
  (f.continuous.comp (continuous_const.add continuous_flow)).intervalIntegrable _ _

variable [IsProbabilityMeasure μ]

private theorem haar_int (f : C(PrimeTorus, ℂ)) : Integrable f μ :=
  ⟨f.continuous.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := ‖f‖) (ae_of_all _ f.norm_coe_le_norm)⟩

private abbrev timeFilter := comap (Prod.fst : ℝ × PrimeTorus → ℝ) atTop

include hinv in
private theorem weyl_span {f : C(PrimeTorus, ℂ)} (hf : f ∈ Submodule.span ℂ (range character)) :
    Tendsto (fun z : ℝ × PrimeTorus => avg f z.1 z.2) timeFilter (𝓝 (∫ x, f x ∂μ)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    by_cases hk : k = 0
    · subst k
      simp only [character, Finsupp.prod_zero_index, ContinuousMap.coe_mk, integral_const,
        probReal_univ, one_smul]
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
      exact (timeAvg_const hz _).symm
    · rw [integral_character μ hinv hk, tendsto_zero_iff_norm_tendsto_zero]
      have h := tendsto_timeAvg_exp (frequency k)
      rw [ite_eq_right (frequency_ne_zero hk)] at h
      refine ((tendsto_zero_iff_norm_tendsto_zero.mp h).comp tendsto_comap).congr ?_
      intro z
      simp only [avg, character_translate, character_flow, TimeLineFourth.timeAvg_const_mul,
        norm_mul, character_norm, one_mul, Function.comp_apply]
  | zero => simp [avg, timeAvg]
  | add f g _ _ hf hg =>
    have hadd (z : ℝ × PrimeTorus) : avg (f + g) z.1 z.2 = avg f z.1 z.2 + avg g z.1 z.2 :=
      timeAvg_add _ _ _ (interval_int f _ _) (interval_int g _ _)
    simpa only [hadd, ContinuousMap.add_apply, integral_add (haar_int μ f) (haar_int μ g)] using hf.add hg
  | smul c f _ hf =>
    simpa only [avg, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul,
      TimeLineFourth.timeAvg_const_mul] using (tendsto_const_nhds (x := c)).mul hf

private theorem avg_dist_le (f g : C(PrimeTorus, ℂ)) {T : ℝ} (hT : 0 < T) (x : PrimeTorus) :
    dist (avg f T x) (avg g T x) ≤ dist f g := by
  rw [dist_eq_norm, avg, avg, timeAvg, timeAvg, ← smul_sub,
    ← intervalIntegral.integral_sub (interval_int f _ _) (interval_int g _ _), norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun t => f (x + primeFlow t) - g (x + primeFlow t))
    (C := dist f g) (fun t _ => by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
  rw [sub_zero, abs_of_pos hT] at h
  calc _ ≤ T⁻¹ * (dist f g * T) := by gcongr
       _ = _ := by field_simp

private theorem integral_dist_le (f g : C(PrimeTorus, ℂ)) :
    dist (∫ y, f y ∂μ) (∫ y, g y ∂μ) ≤ dist f g := by
  rw [dist_eq_norm, ← integral_sub (haar_int μ f) (haar_int μ g)]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f y - g y)
    (C := dist f g) (ae_of_all _ fun y => by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
  simpa only [probReal_univ, mul_one] using h

private theorem uniform_estimate {A : ℝ → PrimeTorus → ℂ} {c : ℂ}
    (h : Tendsto (fun z : ℝ × PrimeTorus => A z.1 z.2) timeFilter (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x, dist c (A T x) < ε := by
  filter_upwards [eventually_comap.mp (Metric.tendsto_nhds.mp h ε hε)] with T hT x
  exact (dist_comm _ _).trans_lt (hT (T, x) rfl)

include hinv in
private theorem uniform_integral (f : C(PrimeTorus, ℂ)) :
    TendstoUniformly (fun T x => timeAvg (fun t => f (x + primeFlow t)) T)
      (fun _ => ∫ y, f y ∂μ) atTop := by
  classical
  have hd : f ∈ closure (Submodule.span ℂ (range character) : Set C(PrimeTorus, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_characters]
    trivial
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hd (ε/3) (by positivity)
  have hi := integral_dist_le μ f g
  have hclose := uniform_estimate (weyl_span μ hinv hg) (show 0 < ε / 3 by positivity)
  filter_upwards [hclose, eventually_gt_atTop (0 : ℝ)] with T hm hT x
  change dist (∫ y, f y ∂μ) (avg f T x) < ε
  calc
    _ ≤ dist (∫ y, f y ∂μ) (∫ y, g y ∂μ) +
        dist (∫ y, g y ∂μ) (avg g T x) + dist (avg g T x) (avg f T x) :=
      dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
      exact add_lt_add (add_lt_add (hi.trans_lt hfg) (hm x))
        ((avg_dist_le g f hT x).trans_lt ((dist_comm g f).trans_lt hfg))
    _ = ε := by ring

end Invariant

/-- Time averages converge to Haar averages uniformly over all starting phases. -/
theorem primeFlow_uniform_haar (f : C(PrimeTorus, ℂ)) :
    TendstoUniformly (fun T x => timeAvg (fun t => f (x + primeFlow t)) T)
      (fun _ => ∫ y, f y ∂primeHaar) atTop :=
  uniform_integral primeHaar (fun t => measurePreserving_add_left primeHaar (primeFlow t)) f

/-- The flow preserves exactly one probability measure on the prime product. -/
theorem primeFlow_unique_invariant (μ : Measure PrimeTorus) [IsProbabilityMeasure μ]
    (hinv : ∀ t, MeasurePreserving (fun x => primeFlow t + x) μ μ) : μ = primeHaar := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(PrimeTorus, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h := tendsto_nhds_unique ((uniform_integral μ hinv g).tendsto_at 0)
    ((primeFlow_uniform_haar g).tendsto_at 0)
  change (∫ x, ((f x : ℝ) : ℂ) ∂μ) = ∫ x, ((f x : ℝ) : ℂ) ∂primeHaar at h
  rw [integral_complex_ofReal (μ := μ) (f := f), integral_complex_ofReal (μ := primeHaar) (f := f)] at h
  exact_mod_cast h

/-- Every forward tail meets every nonempty open set in the product topology. -/
theorem dense_primeFlow_tail (a : ℝ) : Dense (primeFlow '' Ici a) := by
  intro y
  by_contra hy
  obtain ⟨g, hzero, hone, hb⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure (isClosed_singleton (x := y)) (Set.disjoint_singleton_right.mpr hy)
  let f : C(PrimeTorus, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have h := (primeFlow_uniform_haar f).tendsto_at (primeFlow a)
  have he : ∀ᶠ T : ℝ in atTop, timeAvg (fun t => f (primeFlow a + primeFlow t)) T = 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [timeAvg, intervalIntegral.integral_of_le hT]
    have hz : ∀ t ∈ Ioc (0 : ℝ) T, f (primeFlow a + primeFlow t) = 0 := by
      intro t ht
      have := hzero (subset_closure (mem_image_of_mem primeFlow (show a + t ∈ Ici a by
        exact le_add_of_nonneg_right ht.1.le)))
      simpa [f, ← flow_add] using congrArg Complex.ofReal this
    rw [setIntegral_congr_fun measurableSet_Ioc hz]
    simp
  have hi := tendsto_nhds_unique h (tendsto_const_nhds.congr' (he.mono fun _ ht => ht.symm))
  have hreal : (∫ x, g x ∂primeHaar) = 0 := by
    change (∫ x, ((g x : ℝ) : ℂ) ∂primeHaar) = 0 at hi
    rw [integral_complex_ofReal (μ := primeHaar) (f := g)] at hi
    exact_mod_cast hi
  exact (integral_pos_of_integrable_nonneg_ne_zero g.continuous
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => (hb x).1) (show g y ≠ 0 by simp [hone (mem_singleton y)])).ne' hreal

/-- Any finite collection of prime phases can be approximated simultaneously after time `a`. -/
theorem dense_primeFlow_projection (s : Finset Nat.Primes) (a : ℝ) :
    Dense ((fun t (p : s) => primeFlow t p) '' Ici a) := by
  let proj (x : PrimeTorus) (p : s) := x p
  have hc : Continuous proj := continuous_pi fun p => continuous_apply p.val
  have hs : Function.Surjective proj := by
    intro x
    exact ⟨fun p => if h : p ∈ s then x ⟨p,h⟩ else 0, funext fun p => dite_eq_left p.property⟩
  simpa [Set.image_image, proj, Function.comp_def] using
    hs.denseRange.dense_image hc (dense_primeFlow_tail a)

/-- All nonnegative times when angular distance to the antipode is at most `δ`. -/
def oppositeVisits (w δ : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ dist ((t * w : ℝ) : Phase) (Real.pi : Phase) ≤ δ}

private theorem dist_to_antipode_neg (x : Phase) :
    dist (-x) (Real.pi : Phase) = dist x (Real.pi : Phase) := by
  have h : -(Real.pi : Phase) = (Real.pi : Phase) := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← AddCircle.coe_add, ← two_mul, AddCircle.coe_period]
  simpa only [h] using dist_neg_neg x (Real.pi : Phase)

/-- Starting at phase zero with frequency `w ≠ 0`, the first visit to the closed arc
of radius `0 ≤ δ < π` about `π` occurs at time `(π - δ) / |w|`. -/
theorem firstOpposite_isLeast {w δ : ℝ} (hw : w ≠ 0) (hδ : 0 ≤ δ) (hπ : δ < Real.pi) :
    IsLeast (oppositeVisits w δ) ((Real.pi - δ) / |w|) := by
  have hab := abs_pos.mpr hw
  have ht := div_nonneg (sub_nonneg.mpr hπ.le) hab.le
  have endpoint : dist (((Real.pi - δ : ℝ) : Phase)) (Real.pi : Phase) ≤ δ := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, sub_sub_cancel_left]
    exact (QuotientAddGroup.norm_mk_le_norm).trans (by simp [Real.norm_eq_abs, abs_of_nonneg hδ])
  constructor
  · refine ⟨ht, ?_⟩
    rcases hw.lt_or_gt with hw | hw
    · rw [abs_of_neg hw, div_neg, neg_mul, div_mul_cancel₀ _ hw.ne,
        AddCircle.coe_neg, dist_to_antipode_neg]
      exact endpoint
    · rwa [abs_of_pos hw, div_mul_cancel₀ _ hw.ne']
  · rintro t ⟨ht', hd⟩
    have hp : ‖(Real.pi : Phase)‖ = Real.pi := by
      convert AddCircle.norm_half_period_eq (2 * Real.pi) using 1 <;>
        simp [abs_of_pos Real.pi_pos]
    have hnorm : ‖((t * w : ℝ) : Phase)‖ ≤ t * |w| := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht'] using
        (QuotientAddGroup.norm_mk_le_norm : ‖((t * w : ℝ) : Phase)‖ ≤ ‖t * w‖)
    have htri := dist_triangle (0 : Phase) ((t * w : ℝ) : Phase) (Real.pi : Phase)
    rw [dist_zero_left, dist_zero_left, hp] at htri
    apply (div_le_iff₀ hab).mpr
    linarith

/-- The phase read by a signed combination of prime coordinates. -/
def combinationPhase (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) : Phase :=
  k.sum fun p z => z • x p

private theorem combinationPhase_flow (k : Nat.Primes →₀ ℤ) (t : ℝ) :
    combinationPhase k (primeFlow t) = ((t * frequency k : ℝ) : Phase) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))
  change _ = q (t * frequency k)
  simp only [frequency_eq_sum, Finsupp.sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  change k p • ((t * Real.log (p.val : ℝ) : ℝ) : Phase) = ((t * _ : ℝ) : Phase)
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  congr 1
  ring

/-- Suppose a nonzero combination has phase `π` at the target and `0 ≤ δ < π`.
Consider a nonnegative visit time when every coordinate in `k.support` is within `ε`
of its target and the sum of these tolerances weighted by `|k p|` is at most `δ`.
Any such visit occurs no earlier than the combination’s first opposite-arc visit. -/
theorem simultaneous_opposite_time {k : Nat.Primes →₀ ℤ} (hk : k ≠ 0) {y : PrimeTorus}
    (hy : combinationPhase k y = (Real.pi : Phase)) {t ε δ : ℝ} (ht : 0 ≤ t)
    (hδ : 0 ≤ δ) (hπ : δ < Real.pi) (hε : (∑ p ∈ k.support, ‖k p‖) * ε ≤ δ)
    (hnear : ∀ p ∈ k.support, dist (primeFlow t p) (y p) ≤ ε) :
    (Real.pi - δ) / |frequency k| ≤ t := by
  apply (firstOpposite_isLeast (frequency_ne_zero hk) hδ hπ).2
  refine ⟨ht, ?_⟩
  rw [← combinationPhase_flow, ← hy, dist_eq_norm, combinationPhase, combinationPhase,
    Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ k.support, ‖k p • primeFlow t p - k p • y p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ k.support, ‖k p‖ * ε := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← smul_sub]
      exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using hnear p hp) (norm_nonneg _))
    _ ≤ δ := by rwa [← Finset.sum_mul]

/-- A lower bound for nonzero linear forms on one fixed family of prime clocks.
The height is at least two, including for signed unit coefficients. -/
def PrimeLogLowerBound (s : Finset Nat.Primes) (C κ : ℝ) : Prop :=
  0 < C ∧ 0 < κ ∧ ∀ k : Nat.Primes →₀ ℤ, k ≠ 0 → k.support ⊆ s →
    C / (max 2 (s.sup fun p => (k p).natAbs) : ℕ) ^ κ ≤ |frequency k|

/-- A small gap gives a lower bound on the first opposite time. A prime-family linear-form
bound supplies the upper bound for the same first time. -/
theorem primeCombination_firstOpposite_bounds {s : Finset Nat.Primes} {C κ δ d : ℝ}
    (hB : PrimeLogLowerBound s C κ) {k : Nat.Primes →₀ ℤ} (hk : k ≠ 0) (hs : k.support ⊆ s)
    (hδ : 0 ≤ δ) (hπ : δ < Real.pi) (hd : |frequency k| ≤ d) :
    let τ := sInf (oppositeVisits (frequency k) δ)
    τ = (Real.pi - δ) / |frequency k| ∧ (Real.pi - δ) / d ≤ τ ∧
      τ ≤ (Real.pi - δ) * (max 2 (s.sup fun p => (k p).natAbs) : ℕ) ^ κ / C := by
  dsimp only
  rw [(firstOpposite_isLeast (frequency_ne_zero hk) hδ hπ).csInf_eq]
  have hw := abs_pos.mpr (frequency_ne_zero hk)
  have hH : 0 < ((max 2 (s.sup fun p => (k p).natAbs) : ℕ) : ℝ) := by positivity
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hH κ)).mp (hB.2.2 k hk hs)
  refine ⟨rfl, div_le_div_of_nonneg_left (sub_nonneg.mpr hπ.le) hw hd, ?_⟩
  rw [div_le_div_iff₀ hw hB.1]
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hπ.le)]

open scoped symmDiff

/-- Number of subsets of fewer than `r` coordinates of an `n`-cube. -/
def ballSize (n r : ℕ) : ℕ := ∑ j ∈ Finset.range r, n.choose j

/-- Sum of the positive prime frequencies available in a finite family. -/
def logWidth (s : Finset Nat.Primes) : ℝ := ∑ p ∈ s, Real.log (p.val : ℝ)

private theorem mem_bin {d x : ℝ} (hx : 0 ≤ x) {m : ℕ}
    (hm : 0 < m) (h : x ≤ m * d) :
    ∃ j : Fin m, j.val * d ≤ x ∧ x ≤ (j.val + 1 : ℝ) * d := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h' : x ≤ m * d ∧ 0 < m
    · obtain ⟨j, hj⟩ := ih h'.2 h'.1
      exact ⟨j.castSucc, hj⟩
    · refine ⟨Fin.last m, ?_, ?_⟩
      · change (m : ℝ) * d ≤ x
        by_cases hm' : m = 0
        · simpa [hm'] using hx
        · exact le_of_not_ge (fun hle => h' ⟨hle, Nat.pos_of_ne_zero hm'⟩)
      · exact_mod_cast h

private def signedDifference (u v : Finset Nat.Primes) : Nat.Primes →₀ ℤ where
  support := u ∆ v
  toFun p := (if p ∈ u then 1 else 0) - (if p ∈ v then 1 else 0)
  mem_support_toFun p := by
    by_cases hu : p ∈ u <;> by_cases hv : p ∈ v <;> simp [Finset.mem_symmDiff, hu, hv]

private theorem frequency_difference {u v s : Finset Nat.Primes} (hu : u ⊆ s) (hv : v ⊆ s) :
    frequency (signedDifference u v) = logWidth u - logWidth v := by
  have hsub : (signedDifference u v).support ⊆ s :=
    Finset.symmDiff_subset_union.trans (Finset.union_subset hu hv)
  unfold frequency CombinationTones.integerCombinationTone Finsupp.sum
  rw [Finset.sum_subset hsub (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp]; simp)]
  change (∑ p ∈ s, (((if p ∈ u then 1 else 0) - (if p ∈ v then 1 else 0) : ℤ) : ℝ) * _) = _
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1 <;> simp [apply_ite, ite_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hu,
    Finset.inter_eq_right.mpr hv, logWidth]

/-- With `m` bins and Hamming radius `r-1`, one bin contains two subsets at distance
at least `r` whenever `m * ballSize n r < 2^n`. Taking the largest such `m` gives
`ceil (2^n / ballSize n r) - 1`. -/
private theorem gap_of_bin_count (s : Finset Nat.Primes) {r m : ℕ}
    (hr : 0 < r) (hm : 0 < m) (hcount : m * ballSize s.card r < 2 ^ s.card) :
    ∃ k : Nat.Primes →₀ ℤ, k.support ⊆ s ∧ r ≤ k.support.card ∧
      (∀ p, (k p).natAbs ≤ 1) ∧ 0 < |frequency k| ∧ |frequency k| ≤ logWidth s / m := by
  classical
  let d := logWidth s / m
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog (p : Nat.Primes) : 0 ≤ Real.log (p.val : ℝ) :=
    Real.log_nonneg (by exact_mod_cast p.property.one_le)
  have hbin (u : ↥s.powerset) : ∃ j : Fin m,
      j.val * d ≤ logWidth u.val ∧ logWidth u.val ≤ (j.val + 1 : ℝ) * d := by
    apply mem_bin (Finset.sum_nonneg fun p _ => hlog p) hm
    rw [show (m : ℝ) * d = logWidth s by dsimp [d]; field_simp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp u.property) fun p _ _ => hlog p
  choose bin hbin using hbin
  obtain ⟨j, hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card bin
    (show Fintype.card (Fin m) * ballSize s.card r < Fintype.card ↥s.powerset by simpa using hcount)
  let fiber := Finset.univ.filter fun u => bin u = j
  change ballSize s.card r < fiber.card at hj
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hj)
  have hu' := Finset.mem_powerset.mp u.property
  have hex : ∃ v ∈ fiber, r ≤ (u.val ∆ v.val).card := by
    by_contra! h
    let small := (Finset.range r).biUnion fun i => s.powersetCard i
    have hle : fiber.card ≤ small.card := by
      apply Finset.card_le_card_of_injOn (fun v : ↥s.powerset => u.val ∆ v.val)
      · intro v hv
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (h v hv),
          Finset.mem_powersetCard.mpr ⟨Finset.symmDiff_subset_union.trans
            (Finset.union_subset hu' (Finset.mem_powerset.mp v.property)), rfl⟩⟩
      · intro v _ w _ heq
        exact Subtype.ext (symmDiff_right_injective u.val heq)
    have hsmall : small.card ≤ ballSize s.card r := by
      simpa [small, ballSize] using
        (Finset.card_biUnion_le (s := Finset.range r) (t := fun i => s.powersetCard i))
    omega
  obtain ⟨v, hv, huv⟩ := hex
  have hv' := Finset.mem_powerset.mp v.property
  let k := signedDifference u.val v.val
  have hks : k.support = u.val ∆ v.val := rfl
  have hk : k ≠ 0 := by
    intro h
    rw [← hks, h, Finsupp.support_zero, Finset.card_empty] at huv
    omega
  refine ⟨k, Finset.symmDiff_subset_union.trans (Finset.union_subset hu' hv'), huv, ?_,
    abs_pos.mpr (frequency_ne_zero hk), ?_⟩
  · intro p
    change ((if p ∈ u.val then 1 else 0) - (if p ∈ v.val then 1 else 0) : ℤ).natAbs ≤ 1
    split <;> split <;> decide
  · have huj := (Finset.mem_filter.mp hu).2
    have hvj := (Finset.mem_filter.mp hv).2
    have h₁ := hbin u
    have h₂ := hbin v
    rw [huj] at h₁
    rw [hvj] at h₂
    rw [show frequency k = _ from frequency_difference hu' hv']
    change |logWidth u.val - logWidth v.val| ≤ d
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For `n = s.card`, `0 < r ≤ n`, and `B = ballSize n r`, take the largest bin count allowed by the
pigeonhole condition `m * B < 2^n`, namely `m = (2^n - 1) / B` in natural-number
division. Some signed unit combination uses at least `r` primes in `s` and has
absolute frequency in `(0, logWidth s / m]`. -/
theorem exists_large_support_small_prime_gap (s : Finset Nat.Primes) {r : ℕ}
    (hr : 0 < r) (hrn : r ≤ s.card) :
    let m := (2 ^ s.card - 1) / ballSize s.card r
    ∃ k : Nat.Primes →₀ ℤ, k.support ⊆ s ∧ r ≤ k.support.card ∧
      (∀ p, (k p).natAbs ≤ 1) ∧ 0 < |frequency k| ∧ |frequency k| ≤ logWidth s / m := by
  have hB : 0 < ballSize s.card r := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨0, Finset.mem_range.mpr hr, by simp⟩
  have hlt : ballSize s.card r < 2 ^ s.card := by
    rw [← Nat.sum_range_choose, Finset.sum_range_succ, Nat.choose_self]
    exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrn)
      (fun _ _ _ => Nat.zero_le _))
  apply gap_of_bin_count s hr
  · exact Nat.div_pos (by omega) hB
  · have h := Nat.div_mul_le_self (2 ^ s.card - 1) (ballSize s.card r)
    omega

/-- Weighting each binomial coefficient by `2^(n-j)` bounds the small Hamming ball. -/
private theorem ballSize_weight (n r : ℕ) (hr : r ≤ n) :
    2 ^ (n-r) * ballSize n r ≤ 3 ^ n := by
  rw [ballSize, Finset.mul_sum, show 3 ^ n = (1 + 2 : ℕ) ^ n by norm_num, add_pow]
  simp only [one_pow, one_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range r, 2 ^ (n-j) * n.choose j := by
      apply Finset.sum_le_sum
      intro j hj
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp hj; omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (by intros; omega)

private theorem exponential_bin_count {q : ℕ} (hq : 0 < q) :
    2 ^ q * ballSize (8*q) q < 2 ^ (8*q) := by
  have h := ballSize_weight (8*q) q (by omega)
  rw [show 8*q - q = 7*q by omega] at h
  refine lt_of_mul_lt_mul_left (a := 2 ^ (7*q)) ?_ (Nat.zero_le _)
  calc
    _ = 2 ^ q * (2 ^ (7*q) * ballSize (8*q) q) := by ring
    _ ≤ 2 ^ q * 3 ^ (8*q) := Nat.mul_le_mul_left _ h
    _ < 2 ^ (7*q) * 2 ^ (8*q) := by
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_lt_pow_left (by decide) hq.ne'

/-- Let `q > 0`, let `s` contain at least `8q` primes, and let `0 ≤ δ < π`.
Some signed unit combination uses at least `q` primes in `s`. Starting at phase zero,
it takes at least `(π - δ) 2^q / L` time to come within `δ` of `π`, where
`L = ∑ p ∈ s, log p` sums over the entire input family. -/
theorem exists_exponential_firstOpposite (s : Finset Nat.Primes) {q : ℕ} (hq : 0 < q)
    (hn : 8*q ≤ s.card) {δ : ℝ} (hδ : 0 ≤ δ) (hπ : δ < Real.pi) :
    ∃ k : Nat.Primes →₀ ℤ, k.support ⊆ s ∧ q ≤ k.support.card ∧
      (∀ p, (k p).natAbs ≤ 1) ∧
      (Real.pi - δ) * (2 : ℝ)^q / logWidth s ≤ sInf (oppositeVisits (frequency k) δ) := by
  obtain ⟨u, hus, hcard⟩ := Finset.exists_subset_card_eq hn
  obtain ⟨k, hs, hr, hu, hw, hg⟩ := gap_of_bin_count u hq
    (pow_pos (by decide : 0 < 2) q) (by rw [hcard]; exact exponential_bin_count hq)
  have hwidth : logWidth u ≤ logWidth s :=
    Finset.sum_le_sum_of_subset_of_nonneg hus fun p _ _ =>
      Real.log_nonneg (by exact_mod_cast p.property.one_le)
  have hpow : 0 < (2 : ℝ)^q := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ hpow] at hg
  have hgap := hg.trans hwidth
  have hL : 0 < logWidth s := (mul_pos hw hpow).trans_le hgap
  refine ⟨k, hs.trans hus, hr, hu, ?_⟩
  rw [(firstOpposite_isLeast (abs_pos.mp hw) hδ hπ).csInf_eq, div_le_div_iff₀ hL hw]
  nlinarith [mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hπ.le)]

#print axioms frequency_ne_zero
#print axioms primeFlow_uniform_haar
#print axioms primeFlow_unique_invariant
#print axioms dense_primeFlow_tail
#print axioms dense_primeFlow_projection
#print axioms firstOpposite_isLeast
#print axioms simultaneous_opposite_time
#print axioms primeCombination_firstOpposite_bounds
#print axioms exists_large_support_small_prime_gap
#print axioms exists_exponential_firstOpposite

end

end Unification.TimeInfiniteD

#print axioms Unification.TimeInfiniteD.frequency_eq_sum
