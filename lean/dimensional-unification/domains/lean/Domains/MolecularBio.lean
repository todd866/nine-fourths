import Chapters.S9_LivingIngress

/-!
# Domain Bridge: Molecular Biology and Proofreading

Connects kinetic proofreading and membrane/conformational folds to the core spine:
- `proofreading_error_geometric_decay`: each additional proofreading checkpoint (`r₁ < r₂`) strictly
  reduces error probability `q^r` for `0 < q < 1`;
- `proofreading_steps_bounded_by_atp`: finite energy budget `P` with cost `ΔG > 0` per checkpoint
  caps proofreading depth at `r ≤ P / ΔG`, collapsing to `r = 0` at `P ≤ 0`;
- `membrane_fold_locked_energy_bound`: binary lipid-bilayer / conformational folds obey
  `I(β) ≤ β * L(β)`.
-/

namespace Domains.MolecularBio

open DimensionalUnification.S0 DimensionalUnification.S1

private theorem pow_lt_pow_of_lt_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {r₁ r₂ : ℕ} (hlt : r₁ < r₂) : q ^ r₂ < q ^ r₁ := by
  have hstep : ∀ d : ℕ, 0 < d → q ^ (r₁ + d) < q ^ r₁ := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        rw [zero_add, pow_succ]
        exact mul_lt_of_lt_one_right (pow_pos hq0 r₁) hq1
      · have hprev := ih (Nat.pos_of_ne_zero hd0)
        rw [← Nat.add_assoc, pow_succ]
        exact lt_trans (mul_lt_of_lt_one_right (pow_pos hq0 (r₁ + d)) hq1) hprev
  have heq : r₁ + (r₂ - r₁) = r₂ := Nat.add_sub_cancel' hlt.le
  rw [← heq]
  exact hstep (r₂ - r₁) (Nat.sub_pos_of_lt hlt)

/-- Each additional kinetic proofreading step strictly reduces error probability `q^r` while
keeping it strictly positive. -/
theorem proofreading_error_geometric_decay {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {r₁ r₂ : ℕ} (hlt : r₁ < r₂) :
    0 < q ^ r₂ ∧ q ^ r₂ < q ^ r₁ :=
  ⟨pow_pos hq0 r₂, pow_lt_pow_of_lt_pos hq0 hq1 hlt⟩

/-- A finite ATP/free-energy budget `P` with positive cost `ΔG` per proofreading checkpoint caps
checkpoint depth linearly (`r ≤ P / ΔG`) and forces `r = 0` when `P ≤ 0`. -/
theorem proofreading_steps_bounded_by_atp {ΔG P : ℝ} (hG : 0 < ΔG) :
    (∀ r : ℕ, ΔG * (r : ℝ) ≤ P → (r : ℝ) ≤ P / ΔG) ∧
    (P ≤ 0 → ∀ r : ℕ, ΔG * (r : ℝ) ≤ P → r = 0) := by
  refine ⟨fun r hr => (le_div_iff₀ hG).mpr (by linarith), fun hP r hr => ?_⟩
  by_contra hne
  have hpos : 0 < ΔG * (r : ℝ) := mul_pos hG (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
  linarith

/-- Structural information created by a 2-state membrane or conformational fold is bounded above
by `β` times its locked energy. -/
theorem membrane_fold_locked_energy_bound (E : Fin 2 → ℝ) (β : ℝ) :
    foldInfo E β ≤ β * lockedEnergy E β :=
  fold_info_le_beta_locked E β

end Domains.MolecularBio
