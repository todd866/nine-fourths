/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Affine Recursions on ℝ: Fixed Points, Closed Forms, and Convergence

General theory of one-dimensional discrete affine recursions `x ↦ a * x + b`.

Reusable mathematical helper module under `Unification.Spine`; for the canonical seven-item
capstone theorem of the repository, see `Unification.Spine.emergent_spacetime`.

## Main results

* `affineStep_fixed` / `affineStep_fixed_iff`: for `a ≠ 1`, `x* = b / (1 - a)` is the unique
  fixed point of `affineStep a b`.
* `affineStep_iterate_sub_fixed` / `affineStep_iterate_eq`: closed form
  `(affineStep a b)^[t] x₀ = x* + a ^ t * (x₀ - x*)`.
* `affineStep_tendsto`: when `|a| < 1`, `(affineStep a b)^[t] x₀ → b / (1 - a)` as `t → ∞`
  for every initial value `x₀`.
* `affineStep_one_iterate`: in the unit-slope case `a = 1`,
  `(affineStep 1 b)^[t] x₀ = x₀ + t * b`.
-/

namespace Unification.Spine.AffineRecursion

open Filter Topology

noncomputable section

/-- One step of the affine recursion `x ↦ a * x + b`. -/
def affineStep (a b x : ℝ) : ℝ := a * x + b

/-- Unique fixed point `b / (1 - a)` of `affineStep a b` (valid for `a ≠ 1`). -/
def affineFixed (a b : ℝ) : ℝ := b / (1 - a)

/-- For `a ≠ 1`, `affineFixed a b` is a fixed point of `affineStep a b`. -/
theorem affineStep_fixed {a : ℝ} (ha : a ≠ 1) (b : ℝ) :
    affineStep a b (affineFixed a b) = affineFixed a b := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  unfold affineStep affineFixed
  field_simp
  ring

/-- For `a ≠ 1`, `affineFixed a b` is the unique fixed point of `affineStep a b`. -/
theorem affineStep_fixed_iff {a : ℝ} (ha : a ≠ 1) (b x : ℝ) :
    affineStep a b x = x ↔ x = affineFixed a b := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  unfold affineStep affineFixed
  constructor
  · intro h
    rw [eq_div_iff h1]
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Deviation from the fixed point decays geometrically:
`(affineStep a b)^[t] x₀ - x* = a ^ t * (x₀ - x*)`. -/
theorem affineStep_iterate_sub_fixed {a : ℝ} (ha : a ≠ 1) (b x₀ : ℝ) (t : ℕ) :
    (affineStep a b)^[t] x₀ - affineFixed a b = a ^ t * (x₀ - affineFixed a b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hf := affineStep_fixed ha b
    have hstep : affineStep a b ((affineStep a b)^[t] x₀) - affineFixed a b =
        a * ((affineStep a b)^[t] x₀ - affineFixed a b) := by
      conv_lhs => rw [← hf]
      unfold affineStep
      ring
    rw [hstep, ih]
    ring

/-- Closed form for the `t`-th iterate of an affine map (`a ≠ 1`). -/
theorem affineStep_iterate_eq {a : ℝ} (ha : a ≠ 1) (b x₀ : ℝ) (t : ℕ) :
    (affineStep a b)^[t] x₀ = affineFixed a b + a ^ t * (x₀ - affineFixed a b) := by
  linarith [affineStep_iterate_sub_fixed ha b x₀ t]

/-- Global geometric convergence: when `|a| < 1`, the iterates of `affineStep a b` converge to
`affineFixed a b` from every starting value `x₀`. -/
theorem affineStep_tendsto {a : ℝ} (ha : |a| < 1) (b x₀ : ℝ) :
    Tendsto (fun t : ℕ => (affineStep a b)^[t] x₀) atTop (𝓝 (affineFixed a b)) := by
  have hne : a ≠ 1 := by
    intro h
    rw [h, abs_one] at ha
    exact lt_irrefl 1 ha
  simp_rw [affineStep_iterate_eq hne b x₀]
  have hpow : Tendsto (fun t : ℕ => a ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr ha
  have := (hpow.mul_const (x₀ - affineFixed a b)).const_add (affineFixed a b)
  simpa using this

/-- Unit-slope drift: for `a = 1`, `(affineStep 1 b)^[t] x₀ = x₀ + t * b`. -/
theorem affineStep_one_iterate (b x₀ : ℝ) (t : ℕ) :
    (affineStep 1 b)^[t] x₀ = x₀ + t * b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold affineStep
    push_cast
    ring

end

end Unification.Spine.AffineRecursion

#print axioms Unification.Spine.AffineRecursion.affineStep_fixed
#print axioms Unification.Spine.AffineRecursion.affineStep_fixed_iff
#print axioms Unification.Spine.AffineRecursion.affineStep_iterate_sub_fixed
#print axioms Unification.Spine.AffineRecursion.affineStep_iterate_eq
#print axioms Unification.Spine.AffineRecursion.affineStep_tendsto
#print axioms Unification.Spine.AffineRecursion.affineStep_one_iterate
