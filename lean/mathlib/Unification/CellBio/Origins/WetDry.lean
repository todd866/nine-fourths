import Unification.CellBio.Chemistry.Balance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Wet–dry cycles with and without carry-over

The wet phase retains a fraction of the preceding stock. The dry phase adds
a fixed yield. Complete washout erases dependence on the previous cycle.
Positive retention and positive yield give strict accumulation from zero.
Partial retention below one gives a finite limit, while full retention gives
linear growth for positive yield. The yield and retention are inputs. No chemistry producing
them is inferred.

**THESIS.** Carry-over lets an amount measured today retain information
about earlier cycles. With retention between zero and one, the effect of the initial stock decays geometrically.
-/

noncomputable section
namespace Unification.CellBio.Origins

open Filter Topology

def wetDry (ρ yieldPerCycle x : ℝ) : ℝ := ρ * x + yieldPerCycle

/-- For a conserved linear total the added amount must come from outside
the closed reactions. The retained stock is the initial state of this step. -/
theorem total_after_cycle {R S : Type*} [AddCommGroup R] [Module ℝ R]
    [AddCommGroup S] [Module ℝ S] (ν : R →ₗ[ℝ] S) (mass : S →ₗ[ℝ] ℝ)
    (balanced : ∀ r, mass (ν r) = 0) (ρ : ℝ) (x input : S) (r : R) :
    mass (ρ • x + input + ν r) = wetDry ρ (mass input) (mass x) := by
  rw [Chemistry.exchange_balance ν mass balanced, map_smul, smul_eq_mul, wetDry]

theorem washout (b x : ℝ) (n : ℕ) : (wetDry 0 b)^[n + 1] x = b := by
  simp [Function.iterate_succ_apply', wetDry]

theorem initial_difference (ρ b x y : ℝ) (n : ℕ) :
    (wetDry ρ b)^[n] x - (wetDry ρ b)^[n] y = ρ ^ n * (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', wetDry, wetDry,
      add_sub_add_right_eq_sub, ← mul_sub, ih, pow_succ']
    ring

theorem increment (ρ b : ℝ) (n : ℕ) :
    (wetDry ρ b)^[n + 1] 0 - (wetDry ρ b)^[n] 0 = ρ ^ n * b := by
  rw [Function.iterate_succ_apply, initial_difference]
  simp [wetDry]

theorem accumulates {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b) :
    StrictMono (fun n : ℕ => (wetDry ρ b)^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply sub_pos.mp
  rw [increment]
  exact mul_pos (pow_pos hρ n) hb

theorem full_retention (b x : ℝ) (n : ℕ) : (wetDry 1 b)^[n] x = x + n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, wetDry, Nat.cast_succ]
    ring

theorem partial_limit {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (b x : ℝ) :
    Tendsto (fun n : ℕ => (wetDry ρ b)^[n] x) atTop (𝓝 (b / (1 - ρ))) := by
  let z := b / (1 - ρ)
  have hz : Function.IsFixedPt (wetDry ρ b) z := by
    change ρ * (b / (1 - ρ)) + b = b / (1 - ρ)
    field_simp [(sub_pos.mpr h1).ne']
    <;> ring
  have he : ∀ n : ℕ, (wetDry ρ b)^[n] x = ρ ^ n * (x - z) + z := by
    intro n
    have hd := initial_difference ρ b x z n
    rw [(hz.iterate n).eq] at hd
    exact sub_eq_iff_eq_add.mp hd
  simp_rw [he]
  simpa [z] using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const
    (x - z)).add_const z

end Unification.CellBio.Origins
end
