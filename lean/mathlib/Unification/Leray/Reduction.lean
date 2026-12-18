import Mathlib

/-!
# Leray's lower bound from a short-time doubling estimate

This is step (A) of the formalisation of Leray's 1934 lower bound
`‖u(t)‖_∞ ≥ c √(ν / (T − t))` for a smooth Navier–Stokes solution that loses regularity at `T`.
It is pure real analysis about a function `M(t) ≥ 0`, read as `‖u(t)‖_∞`.

**Doubling hypothesis** (`DoublingStep`). There are constants `c₀ > 0`, `ν > 0` and a floor
`B★ > 0` such that, from any time `t₀ ∈ [0, T)` and any level `B ≥ B★` with `M t₀ ≤ B`, the
function stays below `2B` for a time `c₀ ν / B²`:
`∀ t ∈ [t₀, T), B² (t − t₀) < c₀ ν → M t ≤ 2B`. For a Navier–Stokes solution this is the local
a priori estimate (see `Unification.Leray.Bootstrap`). The floor `B★` lets a force enter: with
no force the step holds for every `B★ > 0`.

**THEOREM** (`lower_bound_of_doubling`). If `M` is unbounded on `[t₀, T)` for every `t₀ < T`
(the solution loses regularity at `T`), then `M t₀ ≥ √(c₀ ν / (T − t₀))` at every
`t₀ ∈ [0, T)` with `B★² (T − t₀) < c₀ ν`. `lower_bound_of_doubling_all` drops that restriction
when the step holds for every floor `B★ > 0`.

The proof is the continuation argument: if `M t₀² (T − t₀) < c₀ ν`, one level `B` covers the
whole remaining interval `[t₀, T)`, so `M ≤ 2B` there, contradicting unboundedness.
-/

namespace Unification.Leray

open Set

noncomputable section

/-- `M` is unbounded on `[t₀, T)` for every `t₀ < T`: the solution loses regularity at `T`. -/
def UnboundedNear (M : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t₀ < T, ∀ K : ℝ, ∃ t ∈ Ico t₀ T, K < M t

/-- The short-time doubling estimate: from level `B ≥ B★`, `M` stays at most `2B` for a time
`c₀ ν / B²`. -/
def DoublingStep (M : ℝ → ℝ) (T c₀ ν Bstar : ℝ) : Prop :=
  ∀ t₀ ∈ Ico 0 T, ∀ B : ℝ, Bstar ≤ B → M t₀ ≤ B →
    ∀ t ∈ Ico t₀ T, B ^ 2 * (t - t₀) < c₀ * ν → M t ≤ 2 * B

/-- **THEOREM** (continuation). Under the doubling estimate with floor `B★`, a function
`M` that is unbounded near `T` satisfies `M t₀² (T − t₀) ≥ c₀ ν` whenever
`B★² (T − t₀) < c₀ ν`. -/
theorem sq_mul_gap_ge {M : ℝ → ℝ} {T c₀ ν Bstar : ℝ}
    (hstep : DoublingStep M T c₀ ν Bstar) (hunb : UnboundedNear M T)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (hfloor : Bstar ^ 2 * (T - t₀) < c₀ * ν) :
    c₀ * ν ≤ M t₀ ^ 2 * (T - t₀) := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  set B := max (M t₀) Bstar with hBdef
  have hBcov : B ^ 2 * (T - t₀) < c₀ * ν := by
    rcases le_total (M t₀) Bstar with h | h
    · rw [hBdef, max_eq_right h]; exact hfloor
    · rw [hBdef, max_eq_left h]; exact hlt
  obtain ⟨t, ht, hbig⟩ := hunb t₀ ht₀.2 (2 * B)
  have hcov : B ^ 2 * (t - t₀) < c₀ * ν :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (sq_nonneg B)) hBcov
  have := hstep t₀ ht₀ B (le_max_right _ _) (le_max_left _ _) t ht hcov
  linarith

/-- **THEOREM** (Leray's lower bound from the doubling estimate). Under the doubling estimate
with floor `B★`, if `M` is unbounded near `T`, then `√(c₀ ν / (T − t₀)) ≤ M t₀` at every
`t₀ ∈ [0, T)` with `M t₀ ≥ 0` and `B★² (T − t₀) < c₀ ν`. -/
theorem lower_bound_of_doubling {M : ℝ → ℝ} {T c₀ ν Bstar : ℝ}
    (hstep : DoublingStep M T c₀ ν Bstar) (hunb : UnboundedNear M T)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (hM : 0 ≤ M t₀)
    (hfloor : Bstar ^ 2 * (T - t₀) < c₀ * ν) :
    Real.sqrt (c₀ * ν / (T - t₀)) ≤ M t₀ := by
  have hgap : 0 < T - t₀ := sub_pos.mpr ht₀.2
  have h := sq_mul_gap_ge hstep hunb ht₀ hfloor
  rw [Real.sqrt_le_left hM, div_le_iff₀ hgap]
  exact h

/-- **THEOREM**. Let `c₀ ν > 0` and `M ≥ 0` on `[0, T)`. If the doubling estimate holds for every
floor `B★ > 0` (no force) and `M` is unbounded near `T`, then `√(c₀ ν / (T − t₀)) ≤ M t₀` for
every `t₀ ∈ [0, T)`. -/
theorem lower_bound_of_doubling_all {M : ℝ → ℝ} {T c₀ ν : ℝ} (hc : 0 < c₀ * ν)
    (hstep : ∀ Bstar > 0, DoublingStep M T c₀ ν Bstar) (hunb : UnboundedNear M T)
    (hM : ∀ t ∈ Ico 0 T, 0 ≤ M t) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) :
    Real.sqrt (c₀ * ν / (T - t₀)) ≤ M t₀ := by
  have hgap : 0 < T - t₀ := sub_pos.mpr ht₀.2
  set Bstar := Real.sqrt (c₀ * ν / (2 * (T - t₀))) with hBs
  have hBpos : 0 < Bstar := Real.sqrt_pos.mpr (by positivity)
  refine lower_bound_of_doubling (hstep Bstar hBpos) hunb ht₀ (hM t₀ ht₀) ?_
  rw [hBs, Real.sq_sqrt (by positivity)]
  field_simp
  linarith

/-- The same bound in the form `A (T − t)^{-1/2} ≤ M t` used by `LerayRegistration`, with
`A = √(c₀ ν)`. -/
theorem rpow_form {M : ℝ → ℝ} {T c₀ ν t : ℝ} (ht : t < T)
    (h : Real.sqrt (c₀ * ν / (T - t)) ≤ M t) :
    Real.sqrt (c₀ * ν) * (T - t) ^ (-(1 / 2 : ℝ)) ≤ M t := by
  have hgap : 0 < T - t := sub_pos.mpr ht
  have : Real.sqrt (c₀ * ν / (T - t)) = Real.sqrt (c₀ * ν) * (T - t) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div' _ hgap.le, Real.rpow_neg hgap.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [← this]; exact h

end

end Unification.Leray

#print axioms Unification.Leray.sq_mul_gap_ge
#print axioms Unification.Leray.lower_bound_of_doubling
#print axioms Unification.Leray.lower_bound_of_doubling_all
#print axioms Unification.Leray.rpow_form
