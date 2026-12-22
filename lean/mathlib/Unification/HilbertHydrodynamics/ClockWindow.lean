import Unification.HilbertHydrodynamics.ShearSpine

/-!
# How late can a returning preparation look like the initial one?

The preparation time and the sensor's observation time are separate.
The decoder receives all three coordinates throughout a compact window.
If preparations return in norm at unbounded times, the exact initial
trace is an admissible noisy trace at arbitrarily late times.
-/

namespace HilbertSpine.ShearSector

open Filter Set
open scoped Topology

/-- Norm convergence at preparation implies uniform convergence of the
three readouts on any fixed compact observation window. -/
theorem observation_uniform {u : ℕ → Band} {v : Band}
    (hu : Tendsto u atTop (𝓝 v)) (b g ω γ : ℝ) (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n t => bandObservation b g ω γ t (u n))
      (fun t => bandObservation b g ω γ t v) atTop K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (bandObservation_continuous b g ω γ).continuousOn
  have hc : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
  have hl : Tendsto (fun n => M * ‖v - u n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using (hc.sub hu).norm.const_mul M
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
  intro t ht
  rw [dist_eq_norm, ← map_sub]
  exact ((bandObservation b g ω γ t).le_opNorm _).trans_lt
    ((mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _)).trans_lt hn)

/-- One fixed trace defeats every proposed finite error bound for a given
decoder. The return times need only be unbounded above. -/
theorem late_ambiguity_of_unbounded (X : ℝ → Band) (τ : ℕ → ℝ)
    (hτ : ∀ B : ℝ, ∃ n, B < τ n)
    (hX : Tendsto (fun n => X (τ n)) atTop (𝓝 (X 0)))
    (b g ω γ : ℝ) (K : Set ℝ) (hK : IsCompact K)
    (D : (↥K → ℝ × ℝ × ℝ) → ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ n, R < τ n ∧
      (∀ t ∈ K, dist (bandObservation b g ω γ t (X 0))
        (bandObservation b g ω γ t (X (τ n))) < ε) ∧
      R < |τ n - D (fun t => bandObservation b g ω γ t (X 0))| := by
  let y : ↥K → ℝ × ℝ × ℝ := fun t => bandObservation b g ω γ t (X 0)
  have hu := observation_uniform hX b g ω γ K hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
  obtain ⟨B, hB⟩ := ((finite_Iio N).image τ).bddAbove
  obtain ⟨n, hn⟩ := hτ (max B (max R (R + D y)))
  rw [max_lt_iff, max_lt_iff] at hn
  have hlate : N ≤ n := le_of_not_gt fun hlt => hn.1.not_ge (hB ⟨n, hlt, rfl⟩)
  exact ⟨n, hn.2.1, hN n hlate, (lt_sub_iff_add_lt.mpr hn.2.2).trans_le (le_abs_self _)⟩

/-- With any positive adversarial tolerance, no deterministic decoder
of a compact window has a uniform bound on the preparation-time error. -/
theorem late_ambiguity (X : ℝ → Band) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop atTop)
    (hX : Tendsto (fun n => X (τ n)) atTop (𝓝 (X 0)))
    (b g ω γ : ℝ) (K : Set ℝ) (hK : IsCompact K)
    (D : (↥K → ℝ × ℝ × ℝ) → ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ n, R < τ n ∧ ∃ y : ↥K → ℝ × ℝ × ℝ,
      (∀ t, dist (y t) (bandObservation b g ω γ t (X (τ n))) < ε) ∧
      R < |τ n - D y| := by
  obtain ⟨n, hn, hy, he⟩ := late_ambiguity_of_unbounded X τ
    (fun B => (hτ.eventually_gt_atTop B).exists) hX b g ω γ K hK D hε R
  exact ⟨n, hn, fun t => bandObservation b g ω γ t (X 0), fun t => hy t t.property, he⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.observation_uniform
#print axioms HilbertSpine.ShearSector.late_ambiguity_of_unbounded
#print axioms HilbertSpine.ShearSector.late_ambiguity
