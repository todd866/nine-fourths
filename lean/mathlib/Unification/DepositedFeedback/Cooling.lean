import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pressure support and admission of modes after cooling

For one linear Newtonian barotropic Fourier mode, freeze the positive scale
factor a, gravitational source J = 4πGρ, sound speed c, and expansion rate
H ≥ 0 over the calculation. The characteristic equation below comes from the
pressure term c²k²/a² in the linear Jeans equation. Its growing root describes
local linear amplitude growth. A drop in sound speed is a supplied change of
state; the calculation does not assume that every deposit cools a gas, or
model the deposit's production or persistence.
-/
namespace Unification.CosmologicalFeedback

/-- Existence of a strictly positive real characteristic rate. -/
def HasGrowingRate (H J a c k : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s^2 + 2*H*s = J - c^2*k^2/a^2

noncomputable def jeansWavenumber (a J c : ℝ) : ℝ := a * Real.sqrt J / c

private theorem growing_root_iff {H q : ℝ} (hH : 0 ≤ H) :
    (∃ s : ℝ, 0 < s ∧ s^2 + 2*H*s = q) ↔ 0 < q := by
  constructor
  · rintro ⟨s, hs, h⟩
    nlinarith [sq_pos_of_pos hs, mul_nonneg hH hs.le]
  · intro hq
    have hp : 0 ≤ H^2 + q := by positivity
    have hsq := Real.sq_sqrt hp
    have hr := Real.sqrt_nonneg (H^2 + q)
    have hl : H < Real.sqrt (H^2 + q) := by
      by_contra! bad
      have hab := mul_nonneg (sub_nonneg.mpr bad) (add_nonneg hH hr)
      nlinarith
    refine ⟨Real.sqrt (H^2 + q) - H, sub_pos.mpr hl, ?_⟩
    nlinarith

/-- In the frozen background the unstable band has a strict upper endpoint.
At the Jeans wavenumber there is no positive growth exponent. -/
theorem barotropic_jeans_criterion {H J a c k : ℝ}
    (hH : 0 ≤ H) (hJ : 0 < J) (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) :
    HasGrowingRate H J a c k ↔ k < jeansWavenumber a J c := by
  unfold HasGrowingRate jeansWavenumber
  rw [growing_root_iff hH]
  have hr := Real.sqrt_pos.mpr hJ
  have hq : 0 < c*k/a := div_pos (mul_pos hc hk) ha
  have hsq : c^2*k^2/a^2 = (c*k/a)^2 := by ring
  have hJ' := Real.sq_sqrt hJ.le
  rw [hsq, lt_div_iff₀ hc]
  have he : k*c < a*Real.sqrt J ↔ c*k/a < Real.sqrt J := by
    rw [div_lt_iff₀ ha, mul_comm k c, mul_comm a (Real.sqrt J)]
  rw [he]
  constructor
  · intro h
    by_contra! bad
    have hab := mul_nonneg (sub_nonneg.mpr bad) (add_nonneg hq.le hr.le)
    nlinarith
  · intro h
    have hab := mul_pos (sub_pos.mpr h) (add_pos hr hq)
    nlinarith

/-- Holding expansion and gravitating density fixed, a lower positive sound
speed strictly raises the cutoff. Every wavenumber between the old cutoff
(included) and the new one (excluded) is newly admitted. This interval contains
a positive wavenumber. The conclusion is for a continuum of candidate k. -/
theorem cooling_opens_jeans_band {H J a cool warm : ℝ}
    (hH : 0 ≤ H) (hJ : 0 < J) (ha : 0 < a) (hc : 0 < cool) (hw : cool < warm) :
    let old := jeansWavenumber a J warm
    let newCut := jeansWavenumber a J cool
    old < newCut ∧ (∃ k, 0 < k ∧ old < k ∧ k < newCut) ∧
      ∀ k, old ≤ k → k < newCut →
        HasGrowingRate H J a cool k ∧ ¬ HasGrowingRate H J a warm k := by
  dsimp only
  have hwarm := hc.trans hw
  have hn := mul_pos ha (Real.sqrt_pos.mpr hJ)
  have h_old : 0 < jeansWavenumber a J warm := div_pos hn hwarm
  have hlt : jeansWavenumber a J warm < jeansWavenumber a J cool :=
    div_lt_div_of_pos_left hn hc hw
  refine ⟨hlt, ?_, ?_⟩
  · obtain ⟨k, h₁, h₂⟩ := exists_between hlt
    exact ⟨k, h_old.trans h₁, h₁, h₂⟩
  · intro k hlo hhi
    have hk := h_old.trans_le hlo
    exact ⟨(barotropic_jeans_criterion hH hJ ha hc hk).2 hhi,
      fun growth => (not_lt.mpr hlo) ((barotropic_jeans_criterion hH hJ ha hwarm hk).1 growth)⟩

end Unification.CosmologicalFeedback
