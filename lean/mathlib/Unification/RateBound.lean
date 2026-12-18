import Unification.MeanDimension

/-!
# A fixed extra observation window does not change the rate bound

At each positive resolution the horizon may include a fixed number of
extra coordinates. This number can depend on the resolution because the
infimum over horizons is taken separately at each resolution.
-/

namespace Unification.ChannelBound

open Unification.MeanDimension
open scoped ENNReal

/-- A cover order bound of `n * d + C` at every horizon bounds mean
dimension by `d`, even if different resolutions require different `C`. -/
theorem rate_le {X : Type} [MetricSpace X] {T : X → X} (d : ℕ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, ∀ n : ℕ, dynOrd T n δ ≤ n * d + C) :
    mdim T ≤ (d : ℝ≥0∞) := by
  refine iSup₂_le fun δ hδ => ?_
  obtain ⟨C, hC⟩ := h δ hδ
  have hfinite : mdimAt T δ ≠ ⊤ := by
    have h₁ := mdimAt_le_div T δ (n := 1) le_rfl
    rw [Nat.cast_one, div_one] at h₁
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h₁
  rw [← ENNReal.toReal_le_toReal hfinite (ENNReal.natCast_ne_top d), ENNReal.toReal_natCast]
  by_contra! hlt
  have hgap := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((C : ℝ) / ((mdimAt T δ).toReal - d))
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn₁ : 0 < n := by exact_mod_cast hn'
  have hreal := ENNReal.toReal_mono
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hn₁.ne'))
    (mdimAt_le_div T δ hn₁)
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
  have hbound : (dynOrd T n δ : ℝ) ≤ (n : ℝ) * d + C := by exact_mod_cast hC n
  linarith only [(div_lt_iff₀ hgap).mp hn, (le_div_iff₀ hn').mp hreal, hbound]

end Unification.ChannelBound

#print axioms Unification.ChannelBound.rate_le
