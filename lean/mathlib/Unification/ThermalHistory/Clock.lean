import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A projective clock from the relative and gravitating impulse responses

An observation at `S` has free drift `S-s` from a prior impulse at `s`. The
gravitating response `u(s)` has terminal value zero and terminal derivative
minus one. Positive curvature on the earlier interval makes the response
ratio a strictly ordered label of impulse time.
-/
namespace Unification.CosmologicalThermalMemory

open Set

/-- Gravitating impulse response divided by free relative drift. -/
noncomputable def responseRatio (u : ℝ → ℝ) (S s : ℝ) : ℝ := u s / (S-s)

/-- Ratio of baryon to cold-component density impulse responses for positive
baryon fraction f. It is evaluated only at times strictly before the observation. -/
noncomputable def projectiveClock (f : ℝ) (u : ℝ → ℝ) (S s : ℝ) : ℝ :=
  1 + 1 / (f * (responseRatio u S s - 1))

theorem responseRatio_strictAnti {u : ℝ → ℝ} {s₀ S : ℝ}
    (hc : StrictConvexOn ℝ (Icc s₀ S) u) (hz : u S = 0) :
    StrictAntiOn (responseRatio u S) (Ico s₀ S) := by
  intro x hx y hy hxy
  have h := hc.secant_strict_mono_aux3 (show x ∈ Icc s₀ S from ⟨hx.1,hx.2.le⟩)
    (show S ∈ Icc s₀ S from ⟨hx.1.trans hx.2.le,le_rfl⟩) hxy hy.2
  simpa only [hz, zero_sub, neg_div, neg_lt_neg_iff, responseRatio] using h

/-- Strict convexity and the *one-sided* terminal derivative give the strictly
positive denominator of the clock; no tangent-gap assumption is needed. -/
theorem one_lt_responseRatio {u : ℝ → ℝ} {s₀ S s : ℝ}
    (hc : StrictConvexOn ℝ (Icc s₀ S) u) (hz : u S = 0)
    (hd : HasDerivWithinAt u (-1) (Icc s₀ S) S) (hs : s ∈ Ico s₀ S) :
    1 < responseRatio u S s := by
  have h := hc.slope_lt_of_hasDerivWithinAt (show s ∈ Icc s₀ S from ⟨hs.1,hs.2.le⟩)
    (show S ∈ Icc s₀ S from ⟨hs.1.trans hs.2.le,le_rfl⟩) hs.2 hd
  simpa only [slope_def_field, hz, zero_sub, neg_div, neg_lt_neg_iff, responseRatio] using h

theorem projectiveClock_strictMono {u : ℝ → ℝ} {s₀ S f : ℝ} (hf : 0 < f)
    (hc : StrictConvexOn ℝ (Icc s₀ S) u) (hz : u S = 0)
    (hd : HasDerivWithinAt u (-1) (Icc s₀ S) S) :
    StrictMonoOn (projectiveClock f u S) (Ico s₀ S) := by
  intro x hx y hy hxy
  have pos := mul_pos hf (sub_pos.mpr (one_lt_responseRatio hc hz hd hy))
  have order := mul_lt_mul_of_pos_left (sub_lt_sub_right (responseRatio_strictAnti hc hz hx hy hxy) 1) hf
  exact add_lt_add_right (one_div_lt_one_div_of_lt pos order) 1

/-- Supply continuity and the background growth equation `u'' = g u` on the
interior with positive source term there. Strict convexity is a conclusion. -/
theorem projectiveClock_of_growth_equation {u g : ℝ → ℝ} {s₀ S f : ℝ} (hf : 0 < f)
    (hcont : ContinuousOn u (Icc s₀ S)) (hz : u S = 0)
    (hd : HasDerivWithinAt u (-1) (Icc s₀ S) S)
    (heq : ∀ s ∈ Ioo s₀ S, deriv (deriv u) s = g s * u s)
    (hsource : ∀ s ∈ Ioo s₀ S, 0 < g s * u s) :
    StrictMonoOn (projectiveClock f u S) (Ico s₀ S) := by
  apply projectiveClock_strictMono hf _ hz hd
  apply strictConvexOn_of_deriv2_pos (convex_Icc s₀ S) hcont
  intro s hs
  rw [interior_Icc] at hs
  change 0 < deriv (deriv u) s
  rw [heq s hs]
  exact hsource s hs

theorem projectiveClock_identifies_time {u : ℝ → ℝ} {s₀ S f x y : ℝ} (hf : 0 < f)
    (hc : StrictConvexOn ℝ (Icc s₀ S) u) (hz : u S = 0)
    (hd : HasDerivWithinAt u (-1) (Icc s₀ S) S) (hx : x ∈ Ico s₀ S) (hy : y ∈ Ico s₀ S) :
    projectiveClock f u S x = projectiveClock f u S y ↔ x = y :=
  (projectiveClock_strictMono hf hc hz hd).injOn.eq_iff hx hy

/-- In normalized Einstein–de Sitter variables x=√(a/a_obs), the total-matter
momentum Green response is (x⁻³−x²)/5 and free relative drift is x⁻¹−1. -/
noncomputable def edsResponseRatio (x : ℝ) : ℝ := ((1/x^3-x^2)/5)/(1/x-1)

theorem eds_response_gap {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    edsResponseRatio x - 1 = (1-x)^2*(x^2+3*x+1)/(5*x^2) := by
  unfold edsResponseRatio
  have hden : 1 / x - 1 ≠ 0 := ne_of_gt (sub_pos.mpr ((one_lt_div hx).mpr hx₁))
  field_simp [sub_ne_zero.mpr hx₁.ne']
  ring

theorem eds_clock_closed_form (f : ℝ) {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    1 + 1/(f*(edsResponseRatio x-1)) =
    1 + 5*x^2/(f*(1-x)^2*(x^2+3*x+1)) := by
  rw [eds_response_gap hx hx₁, ← mul_div_assoc, one_div, inv_div]
  ring

/-- A symmetric polynomial in x and its reciprocal makes strict ordering in
the physical scale variable explicit. -/
theorem eds_response_symmetric {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    edsResponseRatio x = ((x+1/x)^2 + (x+1/x) - 1)/5 := by
  have h := eds_response_gap hx hx₁
  have formula : (1-x)^2*(x^2+3*x+1)/(5*x^2) =
      ((x+1/x)^2+(x+1/x)-1)/5 - 1 := by field_simp; ring
  linarith

theorem edsResponseRatio_strictAnti : StrictAntiOn edsResponseRatio (Ioo 0 1) := by
  intro x hx y hy hxy
  have hprod : 0 < x*y := mul_pos hx.1 hy.1
  have hprod1 : x*y < 1 := by nlinarith [mul_lt_mul_of_pos_left hy.2 hx.1, hx.2]
  have hdiff : x+1/x - (y+1/y) = (y-x)*(1/(x*y)-1) := by
    field_simp [ne_of_gt hx.1, ne_of_gt hy.1]
    ring
  have ht : y+1/y < x+1/x := by
    have h := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr ((one_lt_div hprod).mpr hprod1))
    linarith
  rw [eds_response_symmetric hx.1 hx.2, eds_response_symmetric hy.1 hy.2]
  have hypos : 0 ≤ y + 1/y := add_nonneg hy.1.le (one_div_nonneg.mpr hy.1.le)
  nlinarith [sq_lt_sq' (by linarith : -(x+1/x) < y+1/y) ht]

theorem eds_clock_strictMono {f : ℝ} (hf : 0 < f) :
    StrictMonoOn (fun x => 1 + 1/(f*(edsResponseRatio x-1))) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hgap := eds_response_gap hy.1 hy.2
  have hpos : 0 < edsResponseRatio y-1 := by
    rw [hgap]
    have hy0 := hy.1
    have hy1 := sub_pos.mpr hy.2
    positivity
  have h : f*(edsResponseRatio y-1) < f*(edsResponseRatio x-1) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right (edsResponseRatio_strictAnti hx hy hxy) 1) hf
  exact add_lt_add_right (one_div_lt_one_div_of_lt (mul_pos hf hpos) h) 1

end Unification.CosmologicalThermalMemory

#print axioms Unification.CosmologicalThermalMemory.responseRatio_strictAnti
#print axioms Unification.CosmologicalThermalMemory.one_lt_responseRatio
#print axioms Unification.CosmologicalThermalMemory.projectiveClock_strictMono
#print axioms Unification.CosmologicalThermalMemory.projectiveClock_of_growth_equation
#print axioms Unification.CosmologicalThermalMemory.projectiveClock_identifies_time
#print axioms Unification.CosmologicalThermalMemory.eds_response_gap
#print axioms Unification.CosmologicalThermalMemory.eds_clock_closed_form

#print axioms Unification.CosmologicalThermalMemory.edsResponseRatio_strictAnti
#print axioms Unification.CosmologicalThermalMemory.eds_clock_strictMono
