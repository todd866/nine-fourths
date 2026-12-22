import Unification.Leray.Mild
import Unification.Leray.Oseen

/-!
# Leray's lower bound from the Duhamel formula alone

`Unification.Leray.Oseen` proves the Oseen bound (B3) for the operator `oseenOp`, written
through derivatives of the heat kernel, with constant `30√2`. What remains of `MildOseen` is the
Duhamel formula (B2) with that operator. This module states it as the hypothesis structure
`Duhamel` and derives Leray's bound from it.

**HYPOTHESIS** (`Duhamel`, step (B2)). For `0 ≤ t₀ < t < T`,
`u(t) = e^{ν(t−t₀)Δ} u(t₀) − ∫_{t₀}^t oseenOp (ν(t−s)) u(s) ds + ∫_{t₀}^t Φ(ν(t−s), s) ds`, with a
force term `‖Φ‖_∞ ≤ F`. It is constructed for every unforced solution by
`Solution.duhamelOfUnforced` (`Unification.Leray.DuhamelProof`, `Φ = 0`), and for a forced one
under `Solution.ForceBound` by `Solution.duhamel` (`Unification.Leray.DuhamelForced`).

**THEOREM** (`Duhamel.toMildOseen`). `Duhamel` gives `MildOseen` with Oseen constant `30√2`.

**THEOREM** (`leray_lower_bound_of_duhamel`). Under `Duhamel`, if `‖u(t)‖_∞` is unbounded as
`t → T⁻`, then `√(c₀ ν / (T − t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)`, `c₀ = 1/(256 · 1800)`.

**THEOREM** (`leray_lower_bound_of_duhamel_unforced`). With `F = 0`:
`(1/(480√2)) √(ν / (T − t)) ≤ ‖u(t)‖_∞` for every `t ∈ [0, T)`. The constant is absolute.
-/

namespace Unification.Leray

open Set MeasureTheory

noncomputable section

variable {ν T : ℝ}

/-- The Oseen constant `30√2` of `norm_oseenOp_le`. -/
def oseenConst : ℝ := 30 * Real.sqrt 2

lemma oseenConst_pos : 0 < oseenConst := by unfold oseenConst; positivity

/-- **HYPOTHESIS** (step (B2)). The Duhamel formula for `S` with the Oseen operator `oseenOp`
and a bounded force term `Φ`. Constructed by `Solution.duhamelOfUnforced` when `f = 0`. -/
structure Duhamel (S : Solution ν T) where
  /-- The force term `Φ τ s = e^{τΔ} P f(s)`. -/
  Φ : ℝ → ℝ → Space → Space
  F : ℝ
  F_nonneg : 0 ≤ F
  force_bound : ∀ τ > 0, ∀ s ∈ Ico 0 T, ∀ x, ‖Φ τ s x‖ ≤ F
  duhamel : ∀ t₀ ∈ Ico 0 T, ∀ t ∈ Ioo t₀ T, ∀ x,
    S.u t x = (∫ y, heatKernel (ν * (t - t₀)) (x - y) • S.u t₀ y)
      - (∫ s in t₀..t, oseenOp (ν * (t - s)) (S.u s) x) + ∫ s in t₀..t, Φ (ν * (t - s)) s x

/-- **THEOREM**. The Duhamel formula with `oseenOp` gives `MildOseen`, with the Oseen bound
proved (`norm_oseenOp_le`). -/
def Duhamel.toMildOseen {S : Solution ν T} (D : Duhamel S) : MildOseen S where
  O := oseenOp
  Φ := D.Φ
  C := oseenConst
  C_pos := oseenConst_pos
  F := D.F
  F_nonneg := D.F_nonneg
  oseen_bound := fun _ hτ _ _ hv x => norm_oseenOp_le hτ hv x
  force_bound := D.force_bound
  duhamel := D.duhamel

@[simp] lemma Duhamel.toMildOseen_C {S : Solution ν T} (D : Duhamel S) :
    D.toMildOseen.C = oseenConst := rfl

@[simp] lemma Duhamel.toMildOseen_F {S : Solution ν T} (D : Duhamel S) :
    D.toMildOseen.F = D.F := rfl

/-- **THEOREM** (Leray's lower bound from the Duhamel formula, forced). -/
theorem leray_lower_bound_of_duhamel (S : Solution ν T) (D : Duhamel S)
    (hblow : UnboundedNear S.speed T) :
    ∃ t₁ ∈ Ico 0 T, ∀ t ∈ Ico t₁ T,
      Real.sqrt (bootConst oseenConst * ν / (T - t)) ≤ S.speed t :=
  leray_lower_bound S D.toMildOseen hblow

/-- **THEOREM** (Leray's lower bound from the Duhamel formula, unforced). With force bound
`F = 0`, `(1/(480√2)) √(ν / (T − t)) ≤ ‖u(t)‖_∞` for every `t ∈ [0, T)`. -/
theorem leray_lower_bound_of_duhamel_unforced (S : Solution ν T) (D : Duhamel S)
    (hF : D.F = 0) (hblow : UnboundedNear S.speed T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    1 / (480 * Real.sqrt 2) * Real.sqrt (ν / (T - t)) ≤ S.speed t := by
  have h := leray_lower_bound_unforced S D.toMildOseen hF hblow ht
  simp only [Duhamel.toMildOseen_C, oseenConst] at h
  calc 1 / (480 * Real.sqrt 2) * Real.sqrt (ν / (T - t))
      = 1 / (16 * (30 * Real.sqrt 2)) * Real.sqrt (ν / (T - t)) := by ring
    _ ≤ S.speed t := h

end

end Unification.Leray

#print axioms Unification.Leray.leray_lower_bound_of_duhamel
#print axioms Unification.Leray.leray_lower_bound_of_duhamel_unforced
