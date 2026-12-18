import Unification.PrimePulseDetector
import Unification.PrimeExchangeMinimax

/-!
# Exact forecast error conditional on any completed past

Fix a complete history of tick readings through zero. An estimator for
that history may be an arbitrary function of a single new, noisy action
measurement. Every angle in the sector actually occurs on a compatible
Hilbert initial state. This makes the local interval bound sharp even
when the estimator has access to all the past readings.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real

variable {d : ℕ} [NeZero d] (σ : ℝ) (h : 1 < σ) (a : ℝ)
variable (z : ↥(carrier σ h a d)) (i : Fin d)

def agrees (w : ↥(carrier σ h a d)) : Prop :=
  ∀ t : ℤ, t ≤ 0 → history σ h a w t = history σ h a z t

theorem observed_pairs (M y : ℝ) :
    (∃ w, agrees σ h a z w ∧ observation σ h a w i = M ∧
      detector σ h a (sampled σ h a w) i = y) ↔
    ∃ φ ∈ Set.Icc 0 (π/2), action (baseline σ i) (calibration σ i)
      (arccos (detector σ h a z i)) φ (π/2) = M ∧ cos φ = y := by
  constructor
  · rintro ⟨w,hw,rfl,rfl⟩
    have h0 := hw 0 le_rfl
    rw [history_zero, history_zero] at h0
    rw [← h0]
    obtain ⟨x,rfl⟩ := (chart σ h a d).surjective w
    rw [observation_chart, next_chart, detector_chart]
    exact ⟨_,⟨arccos_nonneg _,arccos_le_pi_div_two.mpr (x 1 i).property.1⟩,rfl,
      cos_arccos (by linarith [(x 1 i).property.1]) (x 1 i).property.2⟩
  · rintro ⟨φ,⟨hl,hu⟩,rfl,rfl⟩
    have hcos : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hu⟩
    obtain ⟨w,hw,hn,hm⟩ := extend_past σ h a z i ⟨cos φ,hcos,cos_le_one _⟩
    dsimp only at hm
    rw [arccos_cos hl (by linarith [pi_pos])] at hm
    exact ⟨w,hw,hm,hn⟩

def loss (ε : ℝ) : ℝ := sin (span (calibration σ i) ε) / 2

def estimate (ε : ℝ) : ℝ → ℝ :=
  midrange (baseline σ i) (calibration σ i) (arccos (detector σ h a z i)) ε

/-- No assumptions about the distribution of the hidden coordinates or errors. -/
theorem attainable {ε : ℝ} (hε : 0 ≤ ε) (w : ↥(carrier σ h a d))
    (hw : agrees σ h a z w) {m : ℝ} (hm : |m - observation σ h a w i| ≤ ε) :
    |estimate σ h a z i ε m - detector σ h a (sampled σ h a w) i| ≤ loss σ i ε := by
  obtain ⟨φ,hφ,hM,hy⟩ := (observed_pairs σ h a z i _ _).mp ⟨w,hw,rfl,rfl⟩
  rw [← hM] at hm
  rw [← hy]
  exact minimax_upper _ _ _ _ (calibration_pos σ i) hε hφ hm

theorem unavoidable {ε : ℝ} (hε : 0 ≤ ε) (predict : ℝ → ℝ) :
    ∃ w, agrees σ h a z w ∧ ∃ m, |m - observation σ h a w i| ≤ ε ∧
      loss σ i ε ≤ |predict m - detector σ h a (sampled σ h a w) i| := by
  obtain ⟨m,φ,hφ,hm,he⟩ := minimax_lower (baseline σ i) (calibration σ i)
    (arccos (detector σ h a z i)) ε (calibration_pos σ i) hε predict
  obtain ⟨w,hw,hM,hy⟩ := (observed_pairs σ h a z i _ _).mpr ⟨φ,hφ,rfl,rfl⟩
  exact ⟨w,hw,m,hM.symm ▸ hm,by rw [hy]; exact he⟩

theorem sharp_error {ε r : ℝ} (hε : 0 ≤ ε) :
    (∃ predict : ℝ → ℝ, ∀ w, agrees σ h a z w → ∀ m, |m - observation σ h a w i| ≤ ε →
      |predict m - detector σ h a (sampled σ h a w) i| ≤ r) ↔ loss σ i ε ≤ r := by
  constructor
  · rintro ⟨predict,hp⟩
    obtain ⟨w,hw,m,hm,he⟩ := unavoidable σ h a z i hε predict
    exact he.trans (hp w hw m hm)
  · exact fun hr => ⟨estimate σ h a z i ε, fun w hw _ hm =>
      (attainable σ h a z i hε w hw hm).trans hr⟩

theorem quarter_threshold {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ predict : ℝ → ℝ, ∀ w, agrees σ h a z w → ∀ m, |m - observation σ h a w i| ≤ ε →
      |predict m - detector σ h a (sampled σ h a w) i| < 1/2) ↔
      ε < min (baseline σ i) (weight σ (slots d (-1,i)).val) / 4 := by
  rw [← calibration_threshold, ← angular_resolution_iff (baseline σ i) _ (arccos (detector σ h a z i))
    _ (calibration_pos σ i) hε]
  constructor
  · rintro ⟨predict,hp⟩
    refine ⟨predict,fun φ hφ m hm => ?_⟩
    obtain ⟨w,hw,hM,hy⟩ := (observed_pairs σ h a z i _ _).mpr ⟨φ,hφ,rfl,rfl⟩
    rw [← hM] at hm
    rw [← hy]
    exact hp w hw m hm
  · rintro ⟨predict,hp⟩
    refine ⟨predict,fun w hw m hm => ?_⟩
    obtain ⟨φ,hφ,hM,hy⟩ := (observed_pairs σ h a z i _ _).mp ⟨w,hw,rfl,rfl⟩
    rw [← hM] at hm
    rw [← hy]
    exact hp φ hφ m hm

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.observed_pairs
#print axioms Unification.PrimeTransport.Exchange.attainable
#print axioms Unification.PrimeTransport.Exchange.unavoidable
#print axioms Unification.PrimeTransport.Exchange.sharp_error
#print axioms Unification.PrimeTransport.Exchange.quarter_threshold
