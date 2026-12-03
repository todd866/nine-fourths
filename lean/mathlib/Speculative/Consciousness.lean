import Unification.CodeTiming

/-!
# Consciousness as change in a code-bound whole

Conditional statements about the model of experience supplied by a code map and the
thresholded clock of `Unification.CodeTiming`. The mathematical predicate
`SuppliesChange` tests whether the supplied rate is positive.
-/

namespace Speculative.Consciousness

open Filter MeasureTheory Set Unification.CodeTiming
open scoped Topology

section HingeConnection

/-- **(E5b) Distinct code outputs require consciousness and positive registered time**:
under H2 (with `W` a metric space), if the trajectory's distance is bounded by its
accumulated change `dist (w a) (w b) ≤ ∫_a^b v`, then whenever the code output changes
between `a` and `b` (`codeMap (w a) ≠ codeMap (w b)`), strictly positive accumulated
change and registered time occur and the subject is conscious at some metatime in `[a, b]`. -/
theorem hinge_codeChange_implies_conscious {W Law TestVal Record : Type*}
    [MetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) {w : ℝ → W} {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hnonneg : ∀ τ ∈ Icc a b, 0 ≤ v τ)
    (harc : dist (w a) (w b) ≤ CodeLayer.accumulatedChange v a b)
    (hcode : H.codeMap (w a) ≠ H.codeMap (w b)) :
    0 < CodeLayer.accumulatedChange v a b ∧
    0 < H.layer.registeredTime v a b ∧
    ∃ τ ∈ Icc a b, SuppliesChange v τ := by
  have hwne : w a ≠ w b := fun h => hcode (congrArg H.codeMap h)
  have hdist_pos : 0 < dist (w a) (w b) := dist_pos.mpr hwne
  have hacc_pos : 0 < CodeLayer.accumulatedChange v a b := lt_of_lt_of_le hdist_pos harc
  have hreg_pos : 0 < H.layer.registeredTime v a b := by
    by_contra hle
    have hzero : H.layer.registeredTime v a b = 0 :=
      le_antisymm (not_lt.mp hle) (H.layer.registeredTime_nonneg hab hnonneg)
    have hint_reg : IntegrableOn (fun τ => H.layer.registeredRate (v τ)) (Ioc a b) volume :=
      (H.layer.registeredRate_intervalIntegrable hv
        (by simpa [uIcc_of_le hab] using hnonneg)).1
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun τ => H.layer.registeredRate (v τ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact H.layer.registeredRate_nonneg (hnonneg τ (Ioc_subset_Icc_self hτ))
    have hint_eq0 : ∫ τ in Ioc a b, H.layer.registeredRate (v τ) = 0 := by
      simpa [CodeLayer.registeredTime, intervalIntegral.integral_of_le hab] using hzero
    have hae_reg0 : (fun τ => H.layer.registeredRate (v τ)) =ᵐ[volume.restrict (Ioc a b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_reg).mp hint_eq0
    have hae_v0 : v =ᵐ[volume.restrict (Ioc a b)] 0 := by
      filter_upwards [hae_reg0, ae_restrict_mem measurableSet_Ioc] with τ hτ0 hτmem
      have hnn := hnonneg τ (Ioc_subset_Icc_self hτmem)
      rcases lt_or_eq_of_le hnn with hpos | heq
      · have hpos' : 0 < H.layer.registeredRate (v τ) :=
          (H.layer.registeredRate_pos_iff (v τ)).mpr hpos
        change H.layer.registeredRate (v τ) = 0 at hτ0
        linarith
      · exact heq.symm
    have hacc_zero : CodeLayer.accumulatedChange v a b = 0 := by
      unfold CodeLayer.accumulatedChange
      rw [intervalIntegral.integral_of_le hab, integral_congr_ae hae_v0]
      simp
    linarith
  exact ⟨hacc_pos, hreg_pos,
    exists_conscious_of_registeredTime_pos H.layer hab hnonneg hreg_pos⟩

/-- **(E5c) Record-time factorization**:
an observable along metatime `obs : ℝ → α` factors through the subject's record-time
`t := H.recordTime v τ₀` if and only if it cannot distinguish metatimes with equal
record-time. -/
theorem hinge_record_factors_through_recordTime {W Law TestVal Record α : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) (v : ℝ → ℝ) (τ₀ : ℝ) (obs : ℝ → α) :
    (∃ f : ℝ → α, ∀ τ, obs τ = f (H.recordTime v τ₀ τ)) ↔
      (∀ τ₁ τ₂, H.recordTime v τ₀ τ₁ = H.recordTime v τ₀ τ₂ → obs τ₁ = obs τ₂) := by
  constructor
  · rintro ⟨f, hf⟩ τ₁ τ₂ heq
    rw [hf τ₁, hf τ₂, heq]
  · intro hinv
    classical
    refine ⟨fun r => if hr : ∃ τ, H.recordTime v τ₀ τ = r then obs (Classical.choose hr)
        else obs τ₀, fun τ => ?_⟩
    have hex : ∃ τ', H.recordTime v τ₀ τ' = H.recordTime v τ₀ τ := ⟨τ, rfl⟩
    dsimp only
    simp only [hex, ↓reduceDIte]
    exact hinv τ (Classical.choose hex) (Classical.choose_spec hex).symm

/-- **(E5d) Metatime is not held in the subject's record**:
if the whole is static on any nondegenerate interval `[a, b]` (`a < b`), then record-time
takes the same value at `a` and `b`, so no function of record-time (and hence no readout
from a record stream indexed by record-time) can recover metatime `τ`. -/
theorem hinge_metatime_unrecoverable_of_static {W Law TestVal Record : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) {v : ℝ → ℝ} {τ₀ a b : ℝ}
    (hab : a < b)
    (hstatic : ∀ τ ∈ Icc a b, v τ = 0)
    (hint₀a : IntervalIntegrable (fun τ => H.layer.registeredRate (v τ)) volume τ₀ a) :
    H.recordTime v τ₀ a = H.recordTime v τ₀ b ∧
    ¬ ∃ decode : ℝ → ℝ, ∀ τ, decode (H.recordTime v τ₀ τ) = τ := by
  have hint_ab : IntervalIntegrable (fun τ => H.layer.registeredRate (v τ)) volume a b := by
    have heq : EqOn (fun τ => H.layer.registeredRate (v τ)) (fun _ => (0 : ℝ)) (uIcc a b) := by
      intro τ hτ
      rw [uIcc_of_le hab.le] at hτ
      simp [hstatic τ hτ, H.layer.registeredRate_zero]
    exact intervalIntegrable_const.congr (fun τ hτ => (heq (uIoc_subset_uIcc hτ)).symm)
  have hzero_ab : H.layer.registeredTime v a b = 0 :=
    (static_interval_no_consciousness_no_record H.layer hab.le hstatic).2.2.1
  have hrt_eq : H.recordTime v τ₀ a = H.recordTime v τ₀ b := by
    unfold CodeBoundWhole.recordTime CodeLayer.registeredTime at hzero_ab ⊢
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint₀a hint_ab
    linarith
  refine ⟨hrt_eq, ?_⟩
  rintro ⟨decode, hdec⟩
  have ha := hdec a
  have hb := hdec b
  rw [hrt_eq] at ha
  linarith

/-- **(E5e) Rate-independence of record-time under metatime reparametrization**:
for any continuous monotone reparametrization `φ : ℝ → ℝ` of metatime (`φ' ≥ 0` on
`(min a b, max a b)`), as long as both the original and reparametrized change rates
remain below bandwidth saturation (`≤ B * θ`), the record-time elapsed over `[a, b]`
under the reparametrized metatime equals the record-time elapsed over `[φ a, φ b]` under
the original metatime. -/
theorem hinge_recordTime_reparametrization_invariant {W Law TestVal Record : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) {φ φ' v : ℝ → ℝ} {a b : ℝ}
    (hφ_cont : ContinuousOn φ (uIcc a b))
    (hφ : ∀ τ ∈ Ioo (min a b) (max a b), HasDerivAt φ (φ' τ) τ)
    (hφ'_nonneg : ∀ τ ∈ Ioo (min a b) (max a b), 0 ≤ φ' τ)
    (hunsat₁ : ∀ u ∈ uIcc (φ a) (φ b), v u ≤ H.layer.bandwidth * H.layer.threshold)
    (hunsat₂ : ∀ τ ∈ uIcc a b, v (φ τ) * φ' τ ≤ H.layer.bandwidth * H.layer.threshold) :
    H.layer.registeredTime (fun τ => v (φ τ) * φ' τ) a b =
      H.layer.registeredTime v (φ a) (φ b) := by
  unfold CodeLayer.registeredTime
  have hlhs : EqOn (fun τ => H.layer.registeredRate (v (φ τ) * φ' τ))
      (fun τ => ((fun u => v u / H.layer.threshold) ∘ φ) τ * φ' τ) (uIcc a b) := by
    intro τ hτ
    dsimp only [CodeLayer.registeredRate, Function.comp_apply]
    have hle : (v (φ τ) * φ' τ) / H.layer.threshold ≤ H.layer.bandwidth :=
      (div_le_iff₀ H.layer.threshold_pos).mpr (hunsat₂ τ hτ)
    rw [min_eq_left hle, mul_div_right_comm]
  have hrhs : EqOn (fun u => H.layer.registeredRate (v u))
      (fun u => v u / H.layer.threshold) (uIcc (φ a) (φ b)) := by
    intro u hu
    dsimp only [CodeLayer.registeredRate]
    have hle : v u / H.layer.threshold ≤ H.layer.bandwidth :=
      (div_le_iff₀ H.layer.threshold_pos).mpr (hunsat₁ u hu)
    exact min_eq_left hle
  rw [intervalIntegral.integral_congr hlhs, intervalIntegral.integral_congr hrhs]
  exact intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hφ_cont hφ hφ'_nonneg

/-- **(E5f) Record-time blindness above saturation**:
once two change-rate profiles `v₁, v₂` both saturate the code layer on `[a, b]`
(`B * θ ≤ v₁ τ` and `B * θ ≤ v₂ τ`), they produce the exact same record-time `B * (b - a)`
regardless of how much faster one evolves upstream. -/
theorem hinge_recordTime_blind_above_saturation {W Law TestVal Record : Type*}
    [PseudoMetricSpace W] [Zero TestVal]
    (H : CodeBoundWhole W Law TestVal Record) {v₁ v₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hsat₁ : ∀ τ ∈ Icc a b, H.layer.bandwidth * H.layer.threshold ≤ v₁ τ)
    (hsat₂ : ∀ τ ∈ Icc a b, H.layer.bandwidth * H.layer.threshold ≤ v₂ τ) :
    H.layer.registeredTime v₁ a b = H.layer.bandwidth * (b - a) ∧
    H.layer.registeredTime v₁ a b = H.layer.registeredTime v₂ a b := by
  have heq : ∀ {v : ℝ → ℝ}, (∀ τ ∈ Icc a b, H.layer.bandwidth * H.layer.threshold ≤ v τ) →
      H.layer.registeredTime v a b = H.layer.bandwidth * (b - a) := by
    intro v hsat
    unfold CodeLayer.registeredTime
    have hcongr : EqOn (fun τ => H.layer.registeredRate (v τ)) (fun _ => H.layer.bandwidth)
        (uIcc a b) := by
      intro τ hτ
      rw [uIcc_of_le hab] at hτ
      exact registeredRate_eq_bandwidth_of_saturated H.layer
        ((le_div_iff₀ H.layer.threshold_pos).mpr (hsat τ hτ))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]
  have h1 := heq hsat₁
  have h2 := heq hsat₂
  exact ⟨h1, h1.trans h2.symm⟩

end HingeConnection

end Speculative.Consciousness

#print axioms Speculative.Consciousness.hinge_codeChange_implies_conscious
#print axioms Speculative.Consciousness.hinge_record_factors_through_recordTime
#print axioms Speculative.Consciousness.hinge_metatime_unrecoverable_of_static
#print axioms Speculative.Consciousness.hinge_recordTime_reparametrization_invariant
#print axioms Speculative.Consciousness.hinge_recordTime_blind_above_saturation

/-- Compatibility name for the positive supplied-change predicate. -/
@[deprecated Unification.CodeTiming.SuppliesChange (since := "2026-12-03")]
abbrev Unification.Consciousness.IsConscious {T : Type*} (change : T → ℝ) (τ : T) : Prop :=
  Unification.CodeTiming.SuppliesChange change τ

#print axioms Unification.Consciousness.IsConscious
