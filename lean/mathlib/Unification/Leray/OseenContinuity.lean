import Unification.Leray.DuhamelProof

/-!
# Continuity of the Oseen term in time

For a family `v(s)` of fields, continuous in `(s, y)` on `I × ℝ³` with `I` open, vanishing off
one compact set and bounded by `M`, and a time `τ(s)` continuous and positive at `s₀`,
`s ↦ oseenOp (τ(s)) (v(s)) x` is continuous at `s₀` (`continuousAt_oseenOp`). The forced Duhamel
formula (`Unification.Leray.DuhamelForced`) uses it for measurability of the Oseen integrand.

The transport part and the inner pressure integral are dominated by a constant on a compact
neighbourhood times the indicator of the support set. The outer pressure integral over
`(τ(s), ∞)` is dominated by `14√2 M² σ^{-3/2}` on `(τ(s₀)/2, ∞)`; its integrand is continuous in
`s` at every `σ ≠ τ(s₀)`.
-/

namespace Unification.Leray

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X]

lemma continuousOn_pressureIntegrand_comp {f : X → ℝ} {g h : X → Space} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s)
    (hpos : ∀ x ∈ s, 0 < f x) :
    ContinuousOn (fun x => pressureIntegrand (f x) (g x) (h x)) s := by
  have hG := continuousOn_heatKernel_comp hf hg hpos
  have h3 : ∀ x ∈ s, 8 * f x ^ 3 ≠ 0 := fun x hx => by have := hpos x hx; positivity
  have h2 : ∀ x ∈ s, 4 * f x ^ 2 ≠ 0 := fun x hx => by have := hpos x hx; positivity
  have hi : ContinuousOn (fun x => inner ℝ (g x) (h x)) s := hg.inner hh
  have hA : ContinuousOn (fun x => (-(inner ℝ (g x) (h x) ^ 2) / (8 * f x ^ 3)) • g x) s :=
    ((hi.pow 2).neg.div (continuousOn_const.mul (hf.pow 3)) h3).smul hg
  have hB : ContinuousOn (fun x => (1 / (4 * f x ^ 2)) •
      ((2 * inner ℝ (g x) (h x)) • h x + (‖h x‖ ^ 2) • g x)) s :=
    (continuousOn_const.div (continuousOn_const.mul (hf.pow 2)) h2).smul
      (((continuousOn_const.mul hi).smul hh).add ((hh.norm.pow 2).smul hg))
  have := hG.smul (hA.add hB)
  exact this

lemma continuousOn_transportIntegrand_comp {f : X → ℝ} {g h : X → Space} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s)
    (hpos : ∀ x ∈ s, 0 < f x) :
    ContinuousOn (fun x => transportIntegrand (f x) (g x) (h x)) s := by
  have hG := continuousOn_heatKernel_comp hf hg hpos
  have h2 : ∀ x ∈ s, 2 * f x ≠ 0 := fun x hx => by have := hpos x hx; positivity
  have := ((hG.mul (hg.inner hh)).div (continuousOn_const.mul hf) h2).neg.smul hh
  exact this

variable {v : ℝ → Space → Space} {I : Set ℝ} {K : Set Space} {M : ℝ}

/-- Hypotheses on the family `v`: continuous on `I × ℝ³`, zero off `K`, bounded by `M`. -/
structure FieldFamily (v : ℝ → Space → Space) (I : Set ℝ) (K : Set Space) (M : ℝ) : Prop where
  isOpen : IsOpen I
  compact : IsCompact K
  cont : ContinuousOn (fun z : ℝ × Space => v z.1 z.2) (I ×ˢ univ)
  supp : ∀ s ∈ I, ∀ y ∉ K, v s y = 0
  bound : ∀ s ∈ I, ∀ y, ‖v s y‖ ≤ M

lemma FieldFamily.continuousAt_slice (hv : FieldFamily v I K M) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (y : Space) : ContinuousAt (fun s => v s y) s₀ := by
  have h := hv.cont.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun s hs => ⟨hs, trivial⟩ : MapsTo (fun s : ℝ => (s, y)) I (I ×ˢ univ))
  exact h.continuousAt (hv.isOpen.mem_nhds hs₀)

lemma FieldFamily.slice_continuous (hv : FieldFamily v I K M) {s : ℝ} (hs : s ∈ I) :
    Continuous (v s) := continuous_slice_of_continuousOn hv.cont hs

/-- A compact time interval around `s₀` inside `I`. -/
lemma exists_Icc_nhds {s₀ : ℝ} (hI : IsOpen I) (hs₀ : s₀ ∈ I) :
    ∃ a b, a < s₀ ∧ s₀ < b ∧ Icc a b ⊆ I := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI s₀ hs₀
  refine ⟨s₀ - ε / 2, s₀ + ε / 2, by linarith, by linarith, fun r hr => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hr.1, hr.2]

lemma integrable_indicator_const {C : ℝ} (hK : IsCompact K) :
    Integrable (K.indicator fun _ => C) :=
  (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet

@[simp] lemma pressureIntegrand_zero (σ : ℝ) (z : Space) : pressureIntegrand σ z 0 = 0 := by
  simp [pressureIntegrand]

@[simp] lemma transportIntegrand_zero (τ : ℝ) (z : Space) : transportIntegrand τ z 0 = 0 := by
  simp [transportIntegrand]

lemma continuousAt_pressureIntegrand {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (z w : Space) :
    ContinuousAt (fun q : ℝ × Space × Space => pressureIntegrand q.1 q.2.1 q.2.2) (σ₀, z, w) :=
  (continuousOn_pressureIntegrand_comp continuous_fst.continuousOn
    (continuous_fst.comp continuous_snd).continuousOn
    (continuous_snd.comp continuous_snd).continuousOn (s := Ioi 0 ×ˢ univ)
    (fun _ hq => hq.1)).continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hσ₀, trivial⟩)

lemma continuousAt_transportIntegrand {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (z w : Space) :
    ContinuousAt (fun q : ℝ × Space × Space => transportIntegrand q.1 q.2.1 q.2.2) (σ₀, z, w) :=
  (continuousOn_transportIntegrand_comp continuous_fst.continuousOn
    (continuous_fst.comp continuous_snd).continuousOn
    (continuous_snd.comp continuous_snd).continuousOn (s := Ioi 0 ×ˢ univ)
    (fun _ hq => hq.1)).continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hσ₀, trivial⟩)

/-- **THEOREM**. The inner pressure integral `J(σ, s) = ∫ pressureIntegrand σ (x − y) (v s y) dy`
is continuous at every `(σ₀, s₀)` with `σ₀ > 0` and `s₀ ∈ I`. -/
theorem FieldFamily.continuousAt_pressureSlice (hv : FieldFamily v I K M) {σ₀ s₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hs₀ : s₀ ∈ I) (x : Space) :
    ContinuousAt (fun q : ℝ × ℝ => ∫ y, pressureIntegrand q.1 (x - y) (v q.2 y)) (σ₀, s₀) := by
  obtain ⟨a, b, has, hsb, hab⟩ := exists_Icc_nhds hv.isOpen hs₀
  have hc : ContinuousOn (fun q : ℝ × ℝ × Space => pressureIntegrand q.1 (x - q.2.2) (v q.2.1 q.2.2))
      (Icc (σ₀ / 2) (2 * σ₀) ×ˢ (Icc a b ×ˢ univ)) := by
    refine continuousOn_pressureIntegrand_comp continuous_fst.continuousOn
      (continuous_const.sub (continuous_snd.comp continuous_snd)).continuousOn ?_
      (fun q hq => lt_of_lt_of_le (by linarith) hq.1.1)
    exact hv.cont.comp continuous_snd.continuousOn
      (fun _ hq => ⟨hab hq.2.1, trivial⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod hv.compact)).exists_bound_of_continuousOn
    (hc.mono (prod_mono subset_rfl (prod_mono subset_rfl (subset_univ K))))
  have hnhds : Ioo (σ₀ / 2) (2 * σ₀) ×ˢ Ioo a b ∈ 𝓝 (σ₀, s₀) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds has hsb)
  refine continuousAt_of_dominated (bound := K.indicator fun _ => C) ?_ ?_
    (integrable_indicator_const hv.compact) ?_
  · filter_upwards [hnhds] with q hq
    have hq1 : 0 < q.1 := lt_trans (by linarith) hq.1.1
    have hq2 : q.2 ∈ I := hab (Ioo_subset_Icc_self hq.2)
    have h := continuousOn_pressureIntegrand_comp (s := univ) (f := fun _ : Space => q.1)
      (g := fun y => x - y) (h := v q.2) continuousOn_const
      (continuous_const.sub continuous_id).continuousOn
      (hv.slice_continuous hq2).continuousOn (fun _ _ => hq1)
    exact (continuousOn_univ.mp h).aestronglyMeasurable
  · filter_upwards [hnhds] with q hq
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hC (q.1, q.2, y) ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2, hy⟩
    · rw [indicator_of_notMem hy, hv.supp q.2 (hab (Ioo_subset_Icc_self hq.2)) y hy]
      simp
  · refine Eventually.of_forall fun y => ?_
    have h0 : ContinuousAt (fun q : ℝ × ℝ => v q.2 y) (σ₀, s₀) :=
      ContinuousAt.comp (f := Prod.snd) (g := fun s => v s y) (x := (σ₀, s₀))
        (hv.continuousAt_slice hs₀ y) continuous_snd.continuousAt
    have h1 : ContinuousAt (fun q : ℝ × ℝ => (q.1, x - y, v q.2 y)) (σ₀, s₀) :=
      continuous_fst.continuousAt.prodMk (continuousAt_const.prodMk h0)
    have h2 := ContinuousAt.comp (g := fun q : ℝ × Space × Space => pressureIntegrand q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × ℝ => (q.1, x - y, v q.2 y)) (x := (σ₀, s₀))
      (continuousAt_pressureIntegrand hσ₀ (x - y) (v s₀ y)) h1
    exact h2

/-- **THEOREM**. The pressure part `s ↦ ∫_{τ(s)}^∞ ∫ pressureIntegrand σ (x − y) (v s y) dy dσ`
is continuous at `s₀` when `τ` is continuous and positive at `s₀`. -/
theorem FieldFamily.continuousAt_pressure (hv : FieldFamily v I K M) {τf : ℝ → ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ∈ I) (hτc : ContinuousAt τf s₀) (hτ₀ : 0 < τf s₀) (x : Space) :
    ContinuousAt (fun s => ∫ σ in Ioi (τf s), ∫ y, pressureIntegrand σ (x - y) (v s y)) s₀ := by
  set J : ℝ → ℝ → Space := fun σ s => ∫ y, pressureIntegrand σ (x - y) (v s y) with hJdef
  have hJ : ∀ σ > 0, ∀ s ∈ I, ContinuousAt (fun q : ℝ × ℝ => J q.1 q.2) (σ, s) :=
    fun σ hσ s hs => hv.continuousAt_pressureSlice hσ hs x
  have hrw : (fun s => ∫ σ in Ioi (τf s), J σ s) =
      fun s => ∫ σ, (Ioi (τf s)).indicator (fun σ => J σ s) σ :=
    funext fun s => (integral_indicator measurableSet_Ioi).symm
  show ContinuousAt (fun s => ∫ σ in Ioi (τf s), J σ s) s₀
  rw [hrw]
  set τ₀ := τf s₀
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ I ∧ τ₀ / 2 < τf s :=
    (hv.isOpen.eventually_mem hs₀).and (hτc.eventually (Ioi_mem_nhds (half_lt_self hτ₀)))
  have hb0 : IntegrableOn (fun σ : ℝ => 14 * Real.sqrt 2 * M ^ 2 * σ ^ (-(3 / 2 : ℝ)))
      (Ioi (τ₀ / 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) (half_pos hτ₀)).const_mul _
  have hbint : Integrable ((Ioi (τ₀ / 2)).indicator
      fun σ => 14 * Real.sqrt 2 * M ^ 2 * σ ^ (-(3 / 2 : ℝ))) :=
    hb0.integrable_indicator measurableSet_Ioi
  refine continuousAt_of_dominated ?_ ?_ hbint ?_
  · filter_upwards [hev] with s hs
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr ?_
    refine ContinuousOn.aestronglyMeasurable (fun σ hσ => ?_) measurableSet_Ioi
    have hσ0 : 0 < σ := lt_trans (lt_trans (half_pos hτ₀) hs.2) hσ
    exact ((hJ σ hσ0 s hs.1).comp (continuous_id.prodMk continuous_const).continuousAt
      (x := σ)).continuousWithinAt
  · filter_upwards [hev] with s hs
    refine Eventually.of_forall fun σ => ?_
    by_cases hσ : σ ∈ Ioi (τf s)
    · have hσ' : σ ∈ Ioi (τ₀ / 2) := lt_trans hs.2 hσ
      rw [indicator_of_mem hσ, indicator_of_mem hσ']
      exact norm_pressure_slice_le (lt_trans (half_pos hτ₀) hσ') (hv.bound s hs.1) x
    · rw [indicator_of_notMem hσ, norm_zero]
      refine indicator_nonneg (fun σ hσ => ?_) σ
      have : 0 < σ := lt_trans (half_pos hτ₀) hσ
      positivity
  · filter_upwards [ae_ne_real τ₀] with σ hσ
    rcases lt_or_gt_of_ne hσ with h | h
    · refine (continuousAt_const (y := (0 : Space))).congr ?_
      filter_upwards [hτc.eventually (Ioi_mem_nhds h)] with s hs
      rw [indicator_of_notMem (fun h' : σ ∈ Ioi (τf s) => lt_asymm h' hs)]
    · have hc : ContinuousAt (fun s => J σ s) s₀ :=
        (hJ σ (hτ₀.trans h) s₀ hs₀).comp (continuous_const.prodMk continuous_id).continuousAt
      refine hc.congr ?_
      filter_upwards [hτc.eventually (Iio_mem_nhds h)] with s hs
      rw [indicator_of_mem (show σ ∈ Ioi (τf s) from hs)]

/-- **THEOREM**. The transport part `s ↦ ∫ transportIntegrand (τ(s)) (x − y) (v s y) dy` is
continuous at `s₀` when `τ` is continuous and positive at `s₀`. -/
theorem FieldFamily.continuousAt_transport (hv : FieldFamily v I K M) {τf : ℝ → ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ∈ I) (hτc : ContinuousAt τf s₀) (hτ₀ : 0 < τf s₀) (x : Space) :
    ContinuousAt (fun s => ∫ y, transportIntegrand (τf s) (x - y) (v s y)) s₀ := by
  obtain ⟨a, b, has, hsb, hab⟩ := exists_Icc_nhds hv.isOpen hs₀
  set τ₀ := τf s₀
  have hc : ContinuousOn
      (fun q : ℝ × ℝ × Space => transportIntegrand q.1 (x - q.2.2) (v q.2.1 q.2.2))
      (Icc (τ₀ / 2) (2 * τ₀) ×ˢ (Icc a b ×ˢ univ)) := by
    refine continuousOn_transportIntegrand_comp continuous_fst.continuousOn
      (continuous_const.sub (continuous_snd.comp continuous_snd)).continuousOn ?_
      (fun q hq => lt_of_lt_of_le (by linarith) hq.1.1)
    exact hv.cont.comp continuous_snd.continuousOn (fun _ hq => ⟨hab hq.2.1, trivial⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod hv.compact)).exists_bound_of_continuousOn
    (hc.mono (prod_mono subset_rfl (prod_mono subset_rfl (subset_univ K))))
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo a b ∧ τf s ∈ Ioo (τ₀ / 2) (2 * τ₀) :=
    (isOpen_Ioo.eventually_mem ⟨has, hsb⟩).and
      (hτc.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  refine continuousAt_of_dominated (bound := K.indicator fun _ => C) ?_ ?_
    (integrable_indicator_const hv.compact) ?_
  · filter_upwards [hev] with s hs
    have h1 : 0 < τf s := lt_trans (by linarith) hs.2.1
    have h := continuousOn_transportIntegrand_comp (s := univ) (f := fun _ : Space => τf s)
      (g := fun y => x - y) (h := v s) continuousOn_const
      (continuous_const.sub continuous_id).continuousOn
      (hv.slice_continuous (hab (Ioo_subset_Icc_self hs.1))).continuousOn (fun _ _ => h1)
    exact (continuousOn_univ.mp h).aestronglyMeasurable
  · filter_upwards [hev] with s hs
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hC (τf s, s, y) ⟨Ioo_subset_Icc_self hs.2, Ioo_subset_Icc_self hs.1, hy⟩
    · rw [indicator_of_notMem hy, hv.supp s (hab (Ioo_subset_Icc_self hs.1)) y hy]
      simp
  · refine Eventually.of_forall fun y => ?_
    have h1 : ContinuousAt (fun s => (τf s, x - y, v s y)) s₀ :=
      hτc.prodMk (continuousAt_const.prodMk (hv.continuousAt_slice hs₀ y))
    have h2 := ContinuousAt.comp
      (g := fun q : ℝ × Space × Space => transportIntegrand q.1 q.2.1 q.2.2)
      (f := fun s => (τf s, x - y, v s y)) (x := s₀)
      (continuousAt_transportIntegrand hτ₀ (x - y) (v s₀ y)) h1
    exact h2

/-- **THEOREM** (continuity of the Oseen term in time). Under `FieldFamily`, if `τ` is
continuous and positive at `s₀ ∈ I`, then `s ↦ oseenOp (τ(s)) (v(s)) x` is continuous at
`s₀`. -/
theorem FieldFamily.continuousAt_oseenOp (hv : FieldFamily v I K M) {τf : ℝ → ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ∈ I) (hτc : ContinuousAt τf s₀) (hτ₀ : 0 < τf s₀) (x : Space) :
    ContinuousAt (fun s => oseenOp (τf s) (v s) x) s₀ :=
  (hv.continuousAt_transport hs₀ hτc hτ₀ x).add (hv.continuousAt_pressure hs₀ hτc hτ₀ x)

end

end Unification.Leray

#print axioms Unification.Leray.FieldFamily.continuousAt_pressureSlice
#print axioms Unification.Leray.FieldFamily.continuousAt_pressure
#print axioms Unification.Leray.FieldFamily.continuousAt_transport
#print axioms Unification.Leray.FieldFamily.continuousAt_oseenOp
