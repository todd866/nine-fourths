/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Concavity Helpers and Monotone Comparative Statics on `(0, ∞)`

Reusable convexity and concavity lemmas over `ℝ` with no domain-specific terminology.

Reusable mathematical helper module under `Unification.Spine`; for the canonical seven-item
capstone theorem of the repository, see `Unification.Spine.emergent_spacetime`.

Main lemmas:

* `log_jensen`: two-point Jensen inequality for `Real.log` at `1` and `x > 0`:
  `w · log x ≤ log (1 - w + w · x)` for `w ∈ [0, 1]`.
* `concaveOn_sub_smul_convexOn`: if `B` is concave and `C` is convex on a convex set `S`,
  then `x ↦ B x - r · C x` is concave on `S` for every `r ≥ 0`.
* `hasDerivAt_eq_zero_of_isMaxOn_Ioi`: interior first-order condition on `(0, ∞)`.
* `lt_of_concaveOn_hasDerivAt_pos`: a concave function on `(0, ∞)` with positive derivative
  at `a > 0` attains any global maximum on `(0, ∞)` strictly to the right of `a`.
* `monotoneOn_Ioc_of_concaveOn_isMaxOn`, `antitoneOn_Ici_of_concaveOn_isMaxOn`: unimodal
  monotonicity of a concave function around its global maximum on `(0, ∞)`.
* `argmax_strictAnti_of_concave_sub_convex`: comparative statics for `B x - r · C x`:
  if `0 ≤ r < r'` and `C'(x') > 0` at a maximizer `x'` of `B - r' C`, then every maximizer `x`
  of `B - r C` satisfies `x' < x`.
-/

namespace Unification.Spine.Concavity

open Real Set Filter

noncomputable section

/-- Two-point Jensen inequality for `Real.log` at `1` and `x > 0`:
for `w ∈ [0, 1]` and `x > 0`, `w * log x ≤ log (1 - w + w * x)`. -/
theorem log_jensen {w x : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx : 0 < x) :
    w * log x ≤ log (1 - w + w * x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr one_pos) (mem_Ioi.mpr hx)
    (sub_nonneg.mpr hw1) hw0 (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at h
  exact h

/-- Subtracting a nonnegative multiple of a convex function from a concave function preserves
concavity on any set `S`. -/
theorem concaveOn_sub_smul_convexOn {S : Set ℝ} {r : ℝ} (hr : 0 ≤ r) {B C : ℝ → ℝ}
    (hB : ConcaveOn ℝ S B) (hC : ConvexOn ℝ S C) :
    ConcaveOn ℝ S (fun x => B x - r * C x) :=
  hB.sub (hC.smul hr)

/-- A global maximum on `(0, ∞)` at `x₀ > 0` is a local maximum. -/
theorem isLocalMax_of_isMaxOn_Ioi {g : ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hmax : IsMaxOn g (Ioi 0) x₀) :
    IsLocalMax g x₀ :=
  Filter.eventually_of_mem (Ioi_mem_nhds hx₀) fun _ hx => hmax hx

/-- First-order necessary condition at a global maximum on `(0, ∞)`. -/
theorem hasDerivAt_eq_zero_of_isMaxOn_Ioi {g : ℝ → ℝ} {x₀ d : ℝ}
    (hx₀ : 0 < x₀) (hmax : IsMaxOn g (Ioi 0) x₀) (hd : HasDerivAt g d x₀) :
    d = 0 :=
  (isLocalMax_of_isMaxOn_Ioi hx₀ hmax).hasDerivAt_eq_zero hd

/-- A concave function on `(0, ∞)` with strictly positive derivative at `a > 0` has every
global maximizer `b > 0` strictly to the right of `a`. -/
theorem lt_of_concaveOn_hasDerivAt_pos {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ioi 0) g)
    {a b d : ℝ} (ha : 0 < a) (hd : HasDerivAt g d a) (hdpos : 0 < d)
    (hb : 0 < b) (hmax : IsMaxOn g (Ioi 0) b) :
    a < b := by
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have hslope := hg.le_slope_of_hasDerivAt (mem_Ioi.mpr hb) (mem_Ioi.mpr ha) hlt hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at hslope
    have hba : g a ≤ g b := hmax (mem_Ioi.mpr ha)
    nlinarith
  · subst heq
    have := hasDerivAt_eq_zero_of_isMaxOn_Ioi hb hmax hd
    linarith

/-- A concave function on `(0, ∞)` is nondecreasing on `(0, a]` up to a maximizer `a > 0`. -/
theorem monotoneOn_Ioc_of_concaveOn_isMaxOn {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ioi 0) g)
    {a : ℝ} (ha : 0 < a) (hmax : IsMaxOn g (Ioi 0) a) :
    MonotoneOn g (Ioc 0 a) := by
  intro x hx y hy hxy
  have h := hg.min_le_of_mem_Icc (mem_Ioi.mpr hx.1) (mem_Ioi.mpr ha) ⟨hxy, hy.2⟩
  rwa [min_eq_left (hmax (mem_Ioi.mpr hx.1))] at h

/-- A concave function on `(0, ∞)` is nonincreasing on `[a, ∞)` beyond a maximizer `a > 0`. -/
theorem antitoneOn_Ici_of_concaveOn_isMaxOn {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ioi 0) g)
    {a : ℝ} (ha : 0 < a) (hmax : IsMaxOn g (Ioi 0) a) :
    AntitoneOn g (Ici a) := by
  intro x hx y hy hxy
  have hy0 : 0 < y := lt_of_lt_of_le ha (le_trans hx hxy)
  have h := hg.min_le_of_mem_Icc (mem_Ioi.mpr ha) (mem_Ioi.mpr hy0) ⟨hx, hxy⟩
  rwa [min_eq_right (hmax (mem_Ioi.mpr hy0))] at h

/-- Monotone comparative statics for `x ↦ B x - r * C x` on `(0, ∞)`: with `B` concave, `C`
convex, `0 ≤ r < r'`, and `C'(x') > 0` at a maximizer `x' > 0` of `B - r' C`, every maximizer
`x > 0` of `B - r C` satisfies `x' < x`. -/
theorem argmax_strictAnti_of_concave_sub_convex {B C : ℝ → ℝ}
    (hB : ConcaveOn ℝ (Ioi 0) B) (hC : ConvexOn ℝ (Ioi 0) C)
    {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r < r')
    {x x' b c : ℝ}
    (hx'0 : 0 < x') (hx' : IsMaxOn (fun u => B u - r' * C u) (Ioi 0) x')
    (hx0 : 0 < x) (hx : IsMaxOn (fun u => B u - r * C u) (Ioi 0) x)
    (hBd : HasDerivAt B b x') (hCd : HasDerivAt C c x') (hc : 0 < c) :
    x' < x := by
  have hfoc : b - r' * c = 0 :=
    hasDerivAt_eq_zero_of_isMaxOn_Ioi hx'0 hx' (hBd.sub (hCd.const_mul r'))
  have hd : HasDerivAt (fun u => B u - r * C u) (b - r * c) x' :=
    hBd.sub (hCd.const_mul r)
  refine lt_of_concaveOn_hasDerivAt_pos (concaveOn_sub_smul_convexOn hr hB hC) hx'0 hd ?_ hx0 hx
  nlinarith

end

end Unification.Spine.Concavity

#print axioms Unification.Spine.Concavity.log_jensen
#print axioms Unification.Spine.Concavity.concaveOn_sub_smul_convexOn
#print axioms Unification.Spine.Concavity.isLocalMax_of_isMaxOn_Ioi
#print axioms Unification.Spine.Concavity.hasDerivAt_eq_zero_of_isMaxOn_Ioi
#print axioms Unification.Spine.Concavity.lt_of_concaveOn_hasDerivAt_pos
#print axioms Unification.Spine.Concavity.monotoneOn_Ioc_of_concaveOn_isMaxOn
#print axioms Unification.Spine.Concavity.antitoneOn_Ici_of_concaveOn_isMaxOn
#print axioms Unification.Spine.Concavity.argmax_strictAnti_of_concave_sub_convex
