/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Piecewise

/-!
# Forecast Time-Ladder Interpolation and Rain Rate

This module formalises the real-analytic properties of the Isobar forecast time-ladder blend and
step rain-rate calculation (`crates/isobar-core`, `ladder` and `rain` modules;
`web/src/lib/interpolate.ts`):
* Linear frame blend `v(t) = (1 - t) · a + t · b` for `t ∈ [0, 1]`.
* Piecewise-linear continuity across adjacent ladder knots `h₀ < h₁ < h₂`.
* Rain rate `r = (A₁ - A₀) / gap` over a positive step `gap > 0`.

## Main results

1. `blend_zero`, `blend_one`: endpoint exactness (`v(0) = a`, `v(1) = b`).
2. `blend_mem_Icc`, `blend_ge_min`, `blend_le_max`: no overshoot — for `t ∈ [0, 1]`,
   `min a b ≤ blend a b t ≤ max a b`.
3. `blend_knot_eq` and `continuous_piecewiseLadder` / `continuousAt_piecewiseLadder_knot`:
   segment `k` at `t = 1` equals segment `k + 1` at `t = 0`, and the piecewise-linear ladder
   interpolant is continuous across every knot.
4. `rainRate_nonneg`: monotone accumulation (`A₀ ≤ A₁`) over `gap > 0` gives nonnegative rate.
5. `rainRate_mul_gap`, `rainRate_recovers_accum`, `rainRate_sum_recovers_total`:
   `rate · gap = A₁ - A₀`, recovering both single-step and telescoped multi-step accumulation.
-/

namespace Meteorology.Ladder

open scoped BigOperators

noncomputable section

/-- Linear blend between adjacent forecast frame values `a` and `b` at weight `t`:
`blend a b t = (1 - t) · a + t · b`. -/
def blend (a b t : ℝ) : ℝ :=
  (1 - t) * a + t * b

/-- Normalized interpolation weight `t = (x - h₀) / (h₁ - h₀)` inside a ladder step `[h₀, h₁]`. -/
def timeFraction (h₀ h₁ x : ℝ) : ℝ :=
  (x - h₀) / (h₁ - h₀)

/-- Two-segment piecewise-linear ladder interpolant joining knots `(h₀, v₀) — (h₁, v₁) — (h₂, v₂)`
using the actual step gap `h₁ - h₀` on `x ≤ h₁` and `h₂ - h₁` on `x > h₁`. -/
def piecewiseLadder (h₀ h₁ h₂ v₀ v₁ v₂ : ℝ) (x : ℝ) : ℝ :=
  if x ≤ h₁ then blend v₀ v₁ (timeFraction h₀ h₁ x)
  else blend v₁ v₂ (timeFraction h₁ h₂ x)

/-- Mean rain rate over a forecast step of duration `gap` with cumulative precipitation `a₀` at
the start and `a₁` at the end: `(a₁ - a₀) / gap`. -/
def rainRate (a₀ a₁ gap : ℝ) : ℝ :=
  (a₁ - a₀) / gap

/-- At `t = 0`, the linear blend equals the left endpoint `a`. -/
theorem blend_zero (a b : ℝ) : blend a b 0 = a := by
  unfold blend
  ring

/-- At `t = 1`, the linear blend equals the right endpoint `b`. -/
theorem blend_one (a b : ℝ) : blend a b 1 = b := by
  unfold blend
  ring

/-- Blending equal endpoint values returns that constant for every `t`. -/
theorem blend_const (a t : ℝ) : blend a a t = a := by
  unfold blend
  ring

/-- Lower no-overshoot bound: for `t ∈ [0, 1]`, `min a b ≤ blend a b t`. -/
theorem blend_ge_min {a b t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    min a b ≤ blend a b t := by
  unfold blend
  have h1t : 0 ≤ 1 - t := by linarith
  have ha : min a b ≤ a := min_le_left a b
  have hb : min a b ≤ b := min_le_right a b
  calc
    min a b = (1 - t) * min a b + t * min a b := by ring
    _ ≤ (1 - t) * a + t * b := by
      gcongr

/-- Upper no-overshoot bound: for `t ∈ [0, 1]`, `blend a b t ≤ max a b`. -/
theorem blend_le_max {a b t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    blend a b t ≤ max a b := by
  unfold blend
  have h1t : 0 ≤ 1 - t := by linarith
  have ha : a ≤ max a b := le_max_left a b
  have hb : b ≤ max a b := le_max_right a b
  calc
    (1 - t) * a + t * b ≤ (1 - t) * max a b + t * max a b := by
      gcongr
    _ = max a b := by ring

/-- **No-overshoot theorem:** for `t ∈ [0, 1]`, `blend a b t ∈ [min a b, max a b]`. -/
theorem blend_mem_Icc {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    blend a b t ∈ Set.Icc (min a b) (max a b) :=
  ⟨blend_ge_min ht.1 ht.2, blend_le_max ht.1 ht.2⟩

/-- **Algebraic continuity across a ladder knot:** the blend of segment `k` evaluated at `t = 1`
equals the blend of segment `k + 1` evaluated at `t = 0`. -/
theorem blend_knot_eq (v : ℕ → ℝ) (k : ℕ) :
    blend (v k) (v (k + 1)) 1 = blend (v (k + 1)) (v (k + 2)) 0 := by
  rw [blend_one, blend_zero]

/-- On an increasing ladder step `h₀ < h₁`, any `x ∈ [h₀, h₁]` has normalized weight
`timeFraction h₀ h₁ x ∈ [0, 1]`. -/
theorem timeFraction_mem_Icc {h₀ h₁ x : ℝ} (hh : h₀ < h₁) (hx₀ : h₀ ≤ x) (hx₁ : x ≤ h₁) :
    timeFraction h₀ h₁ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hgap : 0 < h₁ - h₀ := sub_pos.mpr hh
  unfold timeFraction
  constructor
  · exact div_nonneg (sub_nonneg.mpr hx₀) hgap.le
  · rw [div_le_one hgap]
    linarith

/-- `timeFraction h₀ h₁ h₀ = 0` for `h₀ < h₁`. -/
theorem timeFraction_left {h₀ h₁ : ℝ} (_hh : h₀ < h₁) :
    timeFraction h₀ h₁ h₀ = 0 := by
  unfold timeFraction
  simp

/-- `timeFraction h₀ h₁ h₁ = 1` for `h₀ < h₁`. -/
theorem timeFraction_right {h₀ h₁ : ℝ} (hh : h₀ < h₁) :
    timeFraction h₀ h₁ h₁ = 1 := by
  unfold timeFraction
  exact div_self (sub_pos.mpr hh).ne'

/-- The two-segment piecewise ladder attains `v₁` at the shared knot `h₁`. -/
theorem piecewiseLadder_at_knot {h₀ h₁ h₂ : ℝ} (h01 : h₀ < h₁) (v₀ v₁ v₂ : ℝ) :
    piecewiseLadder h₀ h₁ h₂ v₀ v₁ v₂ h₁ = v₁ := by
  unfold piecewiseLadder
  rw [if_pos le_rfl, timeFraction_right h01, blend_one]

/-- **Topological continuity across a ladder knot:** for strictly increasing listed hours
`h₀ < h₁ < h₂`, the piecewise-linear ladder interpolant is continuous on `ℝ` (and in particular
across the knot `h₁`). -/
theorem continuous_piecewiseLadder {h₀ h₁ h₂ : ℝ} (h01 : h₀ < h₁) (h12 : h₁ < h₂)
    (v₀ v₁ v₂ : ℝ) :
    Continuous (piecewiseLadder h₀ h₁ h₂ v₀ v₁ v₂) := by
  unfold piecewiseLadder
  have hf : Continuous (fun x => blend v₀ v₁ (timeFraction h₀ h₁ x)) := by
    unfold blend timeFraction
    fun_prop
  have hg : Continuous (fun x => blend v₁ v₂ (timeFraction h₁ h₂ x)) := by
    unfold blend timeFraction
    fun_prop
  refine Continuous.if_le hf hg continuous_id continuous_const ?_
  intro x hx
  rw [hx, timeFraction_right h01, timeFraction_left h12, blend_one, blend_zero]

/-- Pointwise continuity of the piecewise ladder specifically at the shared knot `h₁`. -/
theorem continuousAt_piecewiseLadder_knot {h₀ h₁ h₂ : ℝ} (h01 : h₀ < h₁) (h12 : h₁ < h₂)
    (v₀ v₁ v₂ : ℝ) :
    ContinuousAt (piecewiseLadder h₀ h₁ h₂ v₀ v₁ v₂) h₁ :=
  (continuous_piecewiseLadder h01 h12 v₀ v₁ v₂).continuousAt

/-- **Nonnegative rain rate:** when cumulative precipitation is monotone (`a₀ ≤ a₁`) and the
step duration `gap > 0`, the step rain rate `(a₁ - a₀) / gap` is nonnegative. -/
theorem rainRate_nonneg {a₀ a₁ gap : ℝ} (hmono : a₀ ≤ a₁) (hgap : 0 < gap) :
    0 ≤ rainRate a₀ a₁ gap :=
  div_nonneg (sub_nonneg.mpr hmono) hgap.le

/-- **Accumulation recovery:** multiplying the step rain rate by the nonzero step duration `gap`
recovers the exact precipitation increment `a₁ - a₀`. -/
theorem rainRate_mul_gap {a₀ a₁ gap : ℝ} (hgap : gap ≠ 0) :
    rainRate a₀ a₁ gap * gap = a₁ - a₀ := by
  unfold rainRate
  exact div_mul_cancel₀ (a₁ - a₀) hgap

/-- Adding `rainRate · gap` to the initial accumulation `a₀` recovers `a₁`. -/
theorem rainRate_recovers_accum {a₀ a₁ gap : ℝ} (hgap : gap ≠ 0) :
    a₀ + rainRate a₀ a₁ gap * gap = a₁ := by
  rw [rainRate_mul_gap hgap]
  ring

/-- **Multi-step conservation:** summing `rainRate · gap` across `n` consecutive steps of
arbitrary nonzero durations telescopes to the exact total accumulation `a n - a 0`. -/
theorem rainRate_sum_recovers_total (a gap : ℕ → ℝ) (n : ℕ) (hgap : ∀ k < n, gap k ≠ 0) :
    ∑ k ∈ Finset.range n, rainRate (a k) (a (k + 1)) (gap k) * gap k = a n - a 0 := by
  have hterm :
      ∑ k ∈ Finset.range n, rainRate (a k) (a (k + 1)) (gap k) * gap k =
        ∑ k ∈ Finset.range n, (a (k + 1) - a k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact rainRate_mul_gap (hgap k (Finset.mem_range.mp hk))
  rw [hterm, Finset.sum_range_sub]

end

end Meteorology.Ladder

-- Print foundations for every theorem in Meteorology.Ladder
#print axioms Meteorology.Ladder.blend_zero
#print axioms Meteorology.Ladder.blend_one
#print axioms Meteorology.Ladder.blend_const
#print axioms Meteorology.Ladder.blend_ge_min
#print axioms Meteorology.Ladder.blend_le_max
#print axioms Meteorology.Ladder.blend_mem_Icc
#print axioms Meteorology.Ladder.blend_knot_eq
#print axioms Meteorology.Ladder.timeFraction_mem_Icc
#print axioms Meteorology.Ladder.timeFraction_left
#print axioms Meteorology.Ladder.timeFraction_right
#print axioms Meteorology.Ladder.piecewiseLadder_at_knot
#print axioms Meteorology.Ladder.continuous_piecewiseLadder
#print axioms Meteorology.Ladder.continuousAt_piecewiseLadder_knot
#print axioms Meteorology.Ladder.rainRate_nonneg
#print axioms Meteorology.Ladder.rainRate_mul_gap
#print axioms Meteorology.Ladder.rainRate_recovers_accum
#print axioms Meteorology.Ladder.rainRate_sum_recovers_total
