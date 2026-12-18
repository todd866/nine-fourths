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

This module formalises the exact real-number (`ℝ`) properties of the Isobar forecast time-ladder
blend, clamped `n`-knot piecewise-linear interpolation, and step rain-rate calculation
(`crates/isobar-core`, `ladder` and `rain` modules; `web/src/lib/interpolate.ts`):
* Linear frame blend `v(t) = (1 - t) · a + t · b` for `t ∈ [0, 1]`.
* Clamped `n`-knot piecewise-linear interpolant `clampedLadder` over any strictly increasing list
  of `(hour, value)` knots: clamps to the first value before the first hour, clamps to the last
  value after the last hour, interpolates linearly on each segment `[hᵢ, hᵢ₊₁]`, stays bounded
  between the knot minimum and maximum for all `x : ℝ`, and is continuous on all of `ℝ`.
* Rain rate `r = (A₁ - A₀) / gap` over a positive step `gap > 0`.

All results are over exact real numbers `ℝ`; floating-point (`f64`) rounding, overflow, and `NaN`
handling in compiled implementations are not formalised here.

## Main results

1. `blend_zero`, `blend_one`: endpoint exactness (`v(0) = a`, `v(1) = b`).
2. `blend_mem_Icc`, `blend_ge_min`, `blend_le_max`: no overshoot — for `t ∈ [0, 1]`,
   `min a b ≤ blend a b t ≤ max a b`.
3. `clampedLadder_left_clamp`, `clampedLadder_right_clamp`: exact clamping before the first knot
   and after the last knot.
4. `clampedLadder_at_knot`, `clampedLadder_on_segment`: exact value at every knot and exact linear
   blend on every interior segment `[hᵢ, hᵢ₊₁]` for any strictly increasing knot list.
5. `clampedLadder_mem_Icc`: global no-overshoot — for every `x : ℝ`,
   `knotsMin ≤ clampedLadder knots x ≤ knotsMax` (where `knotsMin` and `knotsMax` are the exact
   minimum and maximum of the knot values).
6. `continuous_clampedLadder`: `clampedLadder knots` is continuous on all of `ℝ` (in particular
   across every knot, including step-size transitions such as 3 h → 6 h).
7. `rainRate_nonneg`: monotone accumulation (`A₀ ≤ A₁`) over `gap > 0` gives nonnegative rate.
8. `rainRate_mul_gap`, `rainRate_recovers_accum`, `rainRate_sum_recovers_total`:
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

/-- Recursive clamped `n`-knot piecewise-linear ladder interpolant for a nonempty knot list
`(h₀, v₀) :: rest`. Before `h₀` it clamps to `v₀`; on each step `[hᵢ, hᵢ₊₁]` it interpolates
linearly with `timeFraction hᵢ hᵢ₊₁ x`; after the last knot it clamps to the last value. -/
def clampedLadderAux (h₀ v₀ : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => v₀
  | (h₁, v₁) :: rest, x =>
    if x ≤ h₀ then v₀
    else if x ≤ h₁ then blend v₀ v₁ (timeFraction h₀ h₁ x)
    else clampedLadderAux h₁ v₁ rest x

/-- Clamped `n`-knot piecewise-linear ladder interpolant over a list of `(hour, value)` knots
(returning `0` on the empty list). -/
def clampedLadder : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (h₀, v₀) :: rest, x => clampedLadderAux h₀ v₀ rest x

/-- Exact minimum value across a nonempty knot list `(h₀, v₀) :: rest`. -/
def knotsMin (v₀ : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => v₀
  | (_, v₁) :: rest => min v₀ (knotsMin v₁ rest)

/-- Exact maximum value across a nonempty knot list `(h₀, v₀) :: rest`. -/
def knotsMax (v₀ : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => v₀
  | (_, v₁) :: rest => max v₀ (knotsMax v₁ rest)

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
lemma blend_const (a t : ℝ) : blend a a t = a := by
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

/-- `timeFraction h₀ h₁ h₀ = 0`. -/
lemma timeFraction_left (h₀ h₁ : ℝ) :
    timeFraction h₀ h₁ h₀ = 0 := by
  unfold timeFraction
  simp

/-- `timeFraction h₀ h₁ h₁ = 1` for `h₀ < h₁`. -/
lemma timeFraction_right {h₀ h₁ : ℝ} (hh : h₀ < h₁) :
    timeFraction h₀ h₁ h₁ = 1 := by
  unfold timeFraction
  exact div_self (sub_pos.mpr hh).ne'

lemma knotsMin_le_head (v₀ : ℝ) (rest : List (ℝ × ℝ)) : knotsMin v₀ rest ≤ v₀ := by
  cases rest with
  | nil => exact le_rfl
  | cons p tl => exact min_le_left _ _

lemma head_le_knotsMax (v₀ : ℝ) (rest : List (ℝ × ℝ)) : v₀ ≤ knotsMax v₀ rest := by
  cases rest with
  | nil => exact le_rfl
  | cons p tl => exact le_max_left _ _

/-- `knotsMin` is a lower bound on every knot value in `(h₀, v₀) :: rest`. -/
lemma knotsMin_le_of_mem {h₀ v₀ : ℝ} {rest : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ (h₀, v₀) :: rest) : knotsMin v₀ rest ≤ p.2 := by
  induction rest generalizing h₀ v₀ with
  | nil =>
    simp only [List.mem_singleton] at hp
    subst hp
    exact le_rfl
  | cons hd tl ih =>
    rcases hd with ⟨h₁, v₁⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hp')

/-- `knotsMax` is an upper bound on every knot value in `(h₀, v₀) :: rest`. -/
lemma le_knotsMax_of_mem {h₀ v₀ : ℝ} {rest : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ (h₀, v₀) :: rest) : p.2 ≤ knotsMax v₀ rest := by
  induction rest generalizing h₀ v₀ with
  | nil =>
    simp only [List.mem_singleton] at hp
    subst hp
    exact le_rfl
  | cons hd tl ih =>
    rcases hd with ⟨h₁, v₁⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact le_max_left _ _
    · exact le_trans (ih hp') (le_max_right _ _)

/-- `knotsMin` is attained by some knot in `(h₀, v₀) :: rest`. -/
lemma knotsMin_mem (h₀ v₀ : ℝ) (rest : List (ℝ × ℝ)) :
    ∃ p ∈ (h₀, v₀) :: rest, p.2 = knotsMin v₀ rest := by
  induction rest generalizing h₀ v₀ with
  | nil => exact ⟨(h₀, v₀), by simp, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨h₁, v₁⟩
    obtain ⟨p, hp, hpeq⟩ := ih h₁ v₁
    by_cases hle : v₀ ≤ knotsMin v₁ tl
    · exact ⟨(h₀, v₀), List.mem_cons_self, by simp [knotsMin, min_eq_left hle]⟩
    · exact ⟨p, List.mem_cons_of_mem _ hp,
        by simp [knotsMin, min_eq_right (le_of_not_ge hle), hpeq]⟩

/-- `knotsMax` is attained by some knot in `(h₀, v₀) :: rest`. -/
lemma knotsMax_mem (h₀ v₀ : ℝ) (rest : List (ℝ × ℝ)) :
    ∃ p ∈ (h₀, v₀) :: rest, p.2 = knotsMax v₀ rest := by
  induction rest generalizing h₀ v₀ with
  | nil => exact ⟨(h₀, v₀), by simp, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨h₁, v₁⟩
    obtain ⟨p, hp, hpeq⟩ := ih h₁ v₁
    by_cases hle : knotsMax v₁ tl ≤ v₀
    · exact ⟨(h₀, v₀), List.mem_cons_self, by simp [knotsMax, max_eq_left hle]⟩
    · exact ⟨p, List.mem_cons_of_mem _ hp,
        by simp [knotsMax, max_eq_right (le_of_not_ge hle), hpeq]⟩

/-- **Left clamp:** at or before the first knot hour `h₀`, `clampedLadder` returns `v₀`. -/
theorem clampedLadder_left_clamp {h₀ v₀ : ℝ} (rest : List (ℝ × ℝ)) {x : ℝ} (hx : x ≤ h₀) :
    clampedLadder ((h₀, v₀) :: rest) x = v₀ := by
  cases rest with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨h₁, v₁⟩
    simp [clampedLadder, clampedLadderAux, hx]

/-- **Right clamp:** for any strictly increasing nonempty knot list, at or after the last knot
hour, `clampedLadder` returns the last knot's value. -/
theorem clampedLadder_right_clamp {h₀ v₀ : ℝ} {rest : List (ℝ × ℝ)}
    (hinc : List.Pairwise (· < ·) (((h₀, v₀) :: rest).map Prod.fst))
    {x : ℝ} (hx : (((h₀, v₀) :: rest).getLast (List.cons_ne_nil _ _)).1 ≤ x) :
    clampedLadder ((h₀, v₀) :: rest) x =
      (((h₀, v₀) :: rest).getLast (List.cons_ne_nil _ _)).2 := by
  induction rest generalizing h₀ v₀ with
  | nil => simp [clampedLadder, clampedLadderAux]
  | cons hd tl ih =>
    rcases hd with ⟨h₁, v₁⟩
    simp only [List.map_cons] at hinc
    obtain ⟨hrel, htail⟩ := List.pairwise_cons.mp hinc
    have h01 : h₀ < h₁ := hrel h₁ List.mem_cons_self
    have hgetLast :
        ((h₀, v₀) :: (h₁, v₁) :: tl).getLast (List.cons_ne_nil _ _) =
          ((h₁, v₁) :: tl).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil _ _)
    rw [hgetLast] at hx ⊢
    have hlast_mem :
        (((h₁, v₁) :: tl).getLast (List.cons_ne_nil _ _)).1 ∈
          h₁ :: tl.map Prod.fst := by
      have hm := List.getLast_mem (l := (h₁, v₁) :: tl) (List.cons_ne_nil _ _)
      simpa [List.map_cons] using List.mem_map_of_mem (f := Prod.fst) hm
    have h0last : h₀ < (((h₁, v₁) :: tl).getLast (List.cons_ne_nil _ _)).1 :=
      hrel _ hlast_mem
    have hnotle0 : ¬ x ≤ h₀ := not_le.mpr (lt_of_lt_of_le h0last hx)
    simp only [clampedLadder, clampedLadderAux, hnotle0, ite_false]
    by_cases hx1 : x ≤ h₁
    · cases tl with
      | nil =>
        simp only [List.getLast_singleton] at hx ⊢
        have hxeq : x = h₁ := le_antisymm hx1 hx
        simp [hxeq, timeFraction_right h01, blend_one]
      | cons hd₂ tl₂ =>
        rcases hd₂ with ⟨h₂, v₂⟩
        obtain ⟨hrel₁, _⟩ := List.pairwise_cons.mp htail
        have hlast_mem₂ :
            (((h₁, v₁) :: (h₂, v₂) :: tl₂).getLast (List.cons_ne_nil _ _)).1 ∈
              ((h₂, v₂) :: tl₂).map Prod.fst := by
          rw [List.getLast_cons (List.cons_ne_nil _ _)]
          exact List.mem_map_of_mem (f := Prod.fst) (List.getLast_mem (List.cons_ne_nil _ _))
        have h1last : h₁ < (((h₁, v₁) :: (h₂, v₂) :: tl₂).getLast (List.cons_ne_nil _ _)).1 :=
          hrel₁ _ hlast_mem₂
        exact absurd (lt_of_lt_of_le h1last hx) (not_lt.mpr hx1)
    · simp [hx1]
      exact ih htail hx

lemma clampedLadderAux_at_knot {h₀ v₀ : ℝ} {rest : List (ℝ × ℝ)}
    (hinc : List.Pairwise (· < ·) (((h₀, v₀) :: rest).map Prod.fst))
    {p : ℝ × ℝ} (hp : p ∈ (h₀, v₀) :: rest) :
    clampedLadderAux h₀ v₀ rest p.1 = p.2 := by
  induction rest generalizing h₀ v₀ with
  | nil =>
    simp only [List.mem_singleton] at hp
    subst hp
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨h₁, v₁⟩
    simp only [List.map_cons] at hinc
    obtain ⟨hrel, htail⟩ := List.pairwise_cons.mp hinc
    have h01 : h₀ < h₁ := hrel h₁ List.mem_cons_self
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [clampedLadderAux]
    · have h0p : h₀ < p.1 := by
        apply hrel
        simpa [List.map_cons] using List.mem_map_of_mem (f := Prod.fst) hp'
      have hnotle0 : ¬ p.1 ≤ h₀ := not_le.mpr h0p
      simp only [clampedLadderAux, hnotle0, ite_false]
      rcases List.mem_cons.mp hp' with rfl | hp''
      · simp [timeFraction_right h01, blend_one]
      · obtain ⟨hrel₁, _⟩ := List.pairwise_cons.mp htail
        have h1p : h₁ < p.1 := hrel₁ _ (List.mem_map_of_mem (f := Prod.fst) hp'')
        simp [not_le.mpr h1p]
        exact ih htail (List.mem_cons_of_mem _ hp'')

/-- **Exact knot interpolation:** for any strictly increasing knot list, `clampedLadder` attains
the exact value `v` at every knot `(h, v)` in the list. -/
theorem clampedLadder_at_knot {knots : List (ℝ × ℝ)}
    (hinc : List.Pairwise (· < ·) (knots.map Prod.fst))
    {p : ℝ × ℝ} (hp : p ∈ knots) :
    clampedLadder knots p.1 = p.2 := by
  cases knots with
  | nil => cases hp
  | cons hd tl =>
    rcases hd with ⟨h₀, v₀⟩
    exact clampedLadderAux_at_knot hinc hp

/-- **Exact segment formula:** on any adjacent pair `(hᵢ, vᵢ), (hᵢ₊₁, vᵢ₊₁)` in a strictly
increasing knot list, for every `x ∈ [hᵢ, hᵢ₊₁]`, `clampedLadder` equals the linear blend
`blend vᵢ vᵢ₊₁ (timeFraction hᵢ hᵢ₊₁ x)`. -/
theorem clampedLadder_on_segment {pre suf : List (ℝ × ℝ)} {hᵢ vᵢ hⱼ vⱼ x : ℝ}
    (hinc : List.Pairwise (· < ·) ((pre ++ (hᵢ, vᵢ) :: (hⱼ, vⱼ) :: suf).map Prod.fst))
    (hx₀ : hᵢ ≤ x) (hx₁ : x ≤ hⱼ) :
    clampedLadder (pre ++ (hᵢ, vᵢ) :: (hⱼ, vⱼ) :: suf) x =
      blend vᵢ vⱼ (timeFraction hᵢ hⱼ x) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.map_cons] at hinc ⊢
    obtain ⟨hrel, _⟩ := List.pairwise_cons.mp hinc
    have hij : hᵢ < hⱼ := hrel hⱼ List.mem_cons_self
    simp only [clampedLadder, clampedLadderAux]
    by_cases hxi : x ≤ hᵢ
    · have hxeq : x = hᵢ := le_antisymm hxi hx₀
      simp [hxeq, timeFraction_left, blend_zero]
    · simp only [hxi, ite_false, hx₁, ite_true]
  | cons hd tl ih =>
    rcases hd with ⟨h₀, v₀⟩
    simp only [List.cons_append, List.map_cons] at hinc ⊢
    obtain ⟨hrel, htail⟩ := List.pairwise_cons.mp hinc
    cases tl with
    | nil =>
      simp only [List.nil_append, List.map_cons] at hrel htail ⊢
      have h0i : h₀ < hᵢ := hrel hᵢ List.mem_cons_self
      have hnotle0 : ¬ x ≤ h₀ := not_le.mpr (lt_of_lt_of_le h0i hx₀)
      simp only [clampedLadder, clampedLadderAux, hnotle0, ite_false]
      by_cases hxi : x ≤ hᵢ
      · have hxeq : x = hᵢ := le_antisymm hxi hx₀
        simp [hxeq, timeFraction_right h0i, blend_one, timeFraction_left, blend_zero]
      · simp only [hxi, ite_false, hx₁, ite_true]
    | cons hd₁ tl₁ =>
      rcases hd₁ with ⟨h₁, v₁⟩
      simp only [List.cons_append, List.map_cons] at hrel htail ⊢
      have h0i : h₀ < hᵢ := hrel hᵢ (List.mem_cons_of_mem _ (by simp))
      obtain ⟨hrel₁, _⟩ := List.pairwise_cons.mp htail
      have h1i : h₁ < hᵢ := hrel₁ hᵢ (by simp)
      have hnotle0 : ¬ x ≤ h₀ := not_le.mpr (lt_of_lt_of_le h0i hx₀)
      have hnotle1 : ¬ x ≤ h₁ := not_le.mpr (lt_of_lt_of_le h1i hx₀)
      simp only [clampedLadder, clampedLadderAux, hnotle0, hnotle1, ite_false]
      exact ih htail

lemma clampedLadderAux_ge_knotsMin {h₀ v₀ : ℝ} {rest : List (ℝ × ℝ)}
    (hinc : List.Pairwise (· < ·) (((h₀, v₀) :: rest).map Prod.fst)) (x : ℝ) :
    knotsMin v₀ rest ≤ clampedLadderAux h₀ v₀ rest x := by
  induction rest generalizing h₀ v₀ with
  | nil => exact le_rfl
  | cons hd tl ih =>
    rcases hd with ⟨h₁, v₁⟩
    simp only [List.map_cons] at hinc
    obtain ⟨hrel, htail⟩ := List.pairwise_cons.mp hinc
    have h01 : h₀ < h₁ := hrel h₁ List.mem_cons_self
    dsimp only [clampedLadderAux, knotsMin]
    split_ifs with hx0 hx1
    · exact min_le_left _ _
    · have htf := timeFraction_mem_Icc h01 (le_of_not_ge hx0) hx1
      have hge := blend_ge_min (a := v₀) (b := v₁) htf.1 htf.2
      exact le_trans (min_le_min_left v₀ (knotsMin_le_head v₁ tl)) hge
    · exact le_trans (min_le_right _ _) (ih htail)

lemma clampedLadderAux_le_knotsMax {h₀ v₀ : ℝ} {rest : List (ℝ × ℝ)}
    (hinc : List.Pairwise (· < ·) (((h₀, v₀) :: rest).map Prod.fst)) (x : ℝ) :
    clampedLadderAux h₀ v₀ rest x ≤ knotsMax v₀ rest := by
  induction rest generalizing h₀ v₀ with
  | nil => exact le_rfl
  | cons hd tl ih =>
    rcases hd with ⟨h₁, v₁⟩
    simp only [List.map_cons] at hinc
    obtain ⟨hrel, htail⟩ := List.pairwise_cons.mp hinc
    have h01 : h₀ < h₁ := hrel h₁ List.mem_cons_self
    dsimp only [clampedLadderAux, knotsMax]
    split_ifs with hx0 hx1
    · exact le_max_left _ _
    · have htf := timeFraction_mem_Icc h01 (le_of_not_ge hx0) hx1
      have hle := blend_le_max (a := v₀) (b := v₁) htf.1 htf.2
      exact le_trans hle (max_le_max_left v₀ (head_le_knotsMax v₁ tl))
    · exact le_trans (ih htail) (le_max_right _ _)

/-- **Global no-overshoot for the `n`-knot clamped ladder:** for any strictly increasing nonempty
knot list `(h₀, v₀) :: rest` and every `x : ℝ`, `clampedLadder` stays within
`[knotsMin v₀ rest, knotsMax v₀ rest]`. -/
theorem clampedLadder_mem_Icc {h₀ v₀ : ℝ} {rest : List (ℝ × ℝ)}
    (hinc : List.Pairwise (· < ·) (((h₀, v₀) :: rest).map Prod.fst)) (x : ℝ) :
    clampedLadder ((h₀, v₀) :: rest) x ∈ Set.Icc (knotsMin v₀ rest) (knotsMax v₀ rest) :=
  ⟨clampedLadderAux_ge_knotsMin hinc x, clampedLadderAux_le_knotsMax hinc x⟩

lemma continuous_clampedLadderAux {h₀ v₀ : ℝ} {rest : List (ℝ × ℝ)}
    (hinc : List.Pairwise (· < ·) (((h₀, v₀) :: rest).map Prod.fst)) :
    Continuous (clampedLadderAux h₀ v₀ rest) := by
  induction rest generalizing h₀ v₀ with
  | nil => exact continuous_const
  | cons hd tl ih =>
    rcases hd with ⟨h₁, v₁⟩
    simp only [List.map_cons] at hinc
    obtain ⟨hrel, htail⟩ := List.pairwise_cons.mp hinc
    have h01 : h₀ < h₁ := hrel h₁ List.mem_cons_self
    have hseg : Continuous (fun x => blend v₀ v₁ (timeFraction h₀ h₁ x)) := by
      unfold blend timeFraction
      fun_prop
    have hleft : Continuous (fun x => if x ≤ h₀ then v₀ else blend v₀ v₁ (timeFraction h₀ h₁ x)) := by
      refine Continuous.if_le continuous_const hseg continuous_id continuous_const ?_
      intro x hx
      rw [hx, timeFraction_left, blend_zero]
    have hright : Continuous (clampedLadderAux h₁ v₁ tl) := ih htail
    have hfun :
        clampedLadderAux h₀ v₀ ((h₁, v₁) :: tl) =
          fun x => if x ≤ h₁ then
            (if x ≤ h₀ then v₀ else blend v₀ v₁ (timeFraction h₀ h₁ x))
          else clampedLadderAux h₁ v₁ tl x := by
      funext x
      dsimp only [clampedLadderAux]
      by_cases hx0 : x ≤ h₀
      · have hx1 : x ≤ h₁ := le_trans hx0 h01.le
        simp [hx0, hx1]
      · by_cases hx1 : x ≤ h₁
        · simp [hx0, hx1]
        · simp [hx0, hx1]
    rw [hfun]
    refine Continuous.if_le hleft hright continuous_id continuous_const ?_
    intro x hx
    simp only [hx, not_le.mpr h01, ite_false, timeFraction_right h01, blend_one]
    exact (clampedLadder_left_clamp tl le_rfl).symm

/-- **Global continuity of the `n`-knot clamped ladder:** for any strictly increasing knot list
`knots`, `clampedLadder knots` is continuous on all of `ℝ` (including at every knot and step-size
transition). -/
theorem continuous_clampedLadder {knots : List (ℝ × ℝ)}
    (hinc : List.Pairwise (· < ·) (knots.map Prod.fst)) :
    Continuous (clampedLadder knots) := by
  cases knots with
  | nil => exact continuous_const
  | cons hd tl =>
    rcases hd with ⟨h₀, v₀⟩
    exact continuous_clampedLadderAux hinc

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

-- Print foundations for every theorem and lemma in Meteorology.Ladder
#print axioms Meteorology.Ladder.blend_zero
#print axioms Meteorology.Ladder.blend_one
#print axioms Meteorology.Ladder.blend_const
#print axioms Meteorology.Ladder.blend_ge_min
#print axioms Meteorology.Ladder.blend_le_max
#print axioms Meteorology.Ladder.blend_mem_Icc
#print axioms Meteorology.Ladder.timeFraction_mem_Icc
#print axioms Meteorology.Ladder.timeFraction_left
#print axioms Meteorology.Ladder.timeFraction_right
#print axioms Meteorology.Ladder.knotsMin_le_head
#print axioms Meteorology.Ladder.head_le_knotsMax
#print axioms Meteorology.Ladder.knotsMin_le_of_mem
#print axioms Meteorology.Ladder.le_knotsMax_of_mem
#print axioms Meteorology.Ladder.knotsMin_mem
#print axioms Meteorology.Ladder.knotsMax_mem
#print axioms Meteorology.Ladder.clampedLadder_left_clamp
#print axioms Meteorology.Ladder.clampedLadder_right_clamp
#print axioms Meteorology.Ladder.clampedLadderAux_at_knot
#print axioms Meteorology.Ladder.clampedLadder_at_knot
#print axioms Meteorology.Ladder.clampedLadder_on_segment
#print axioms Meteorology.Ladder.clampedLadderAux_ge_knotsMin
#print axioms Meteorology.Ladder.clampedLadderAux_le_knotsMax
#print axioms Meteorology.Ladder.clampedLadder_mem_Icc
#print axioms Meteorology.Ladder.continuous_clampedLadderAux
#print axioms Meteorology.Ladder.continuous_clampedLadder
#print axioms Meteorology.Ladder.rainRate_nonneg
#print axioms Meteorology.Ladder.rainRate_mul_gap
#print axioms Meteorology.Ladder.rainRate_recovers_accum
#print axioms Meteorology.Ladder.rainRate_sum_recovers_total
