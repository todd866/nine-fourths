import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Frequency response of the real-place relaxation modes

The decay rates are λₘ = 1/2 + 2m. For a mode driven at angular frequency ξ,
the transfer from the input to the derivative of its relaxed amplitude is
iξ / (λₘ + iξ). The results below establish the loss of this mode and bound
the error from truncating the sum at any finite upper index. -/

namespace Unification.WeilOscillatorResponse

noncomputable section

/-- Decay rate of mode m. -/
def rate (m : ℕ) : ℝ := 1 / 2 + 2 * m

/-- Complex transfer to the derivative of a mode satisfying y' + a y = f. -/
def transfer (a ξ : ℝ) : ℂ := (ξ * Complex.I) / (a + ξ * Complex.I)

/-- Contribution of a mode to the multiplier of the real-place energy. -/
def loss (a ξ : ℝ) : ℝ := 2 * ξ ^ 2 / (a * (a ^ 2 + ξ ^ 2))

theorem rate_pos (m : ℕ) : 0 < rate m := by
  unfold rate
  positivity

theorem rate_succ (m : ℕ) : rate (m + 1) = rate m + 2 := by
  simp [rate, Nat.cast_add]
  ring

/-- The dissipative response is the squared transfer magnitude times 2/a. -/
theorem transfer_loss (a ξ : ℝ) :
    (2 / a) * Complex.normSq (transfer a ξ) = loss a ξ := by
  simp only [transfer, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_I,
    mul_one, Complex.normSq_ofReal]
  rw [Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, loss, pow_two, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Difference between the static resolvent and the real part of the driven
resolvent, including the factor of two in the real-place multiplier. -/
theorem resolvent_loss {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    2 * (1 / a - ((a + ξ * Complex.I : ℂ)⁻¹).re) = loss a ξ := by
  have hd : 0 < a ^ 2 + ξ ^ 2 := by positivity
  rw [Complex.inv_re, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, loss, ← sq]
  field_simp
  ring

theorem loss_nonneg {a : ℝ} (ha : 0 < a) (ξ : ℝ) : 0 ≤ loss a ξ := by
  unfold loss
  positivity

/-- Total loss of the finite bank is exactly the sum of its squared outputs. -/
theorem bank_response (N : ℕ) (ξ : ℝ) :
    ∑ m ∈ Finset.range N, (2 / rate m) * Complex.normSq (transfer (rate m) ξ) =
      ∑ m ∈ Finset.range N, loss (rate m) ξ := by
  simp_rw [transfer_loss]

/-- One-mode majorant that telescopes because consecutive rates differ by two. -/
private theorem loss_le_difference {a : ℝ} (ha : 1 < a) (ξ : ℝ) :
    loss a ξ ≤ ξ ^ 2 / (2 * (a - 1) ^ 2) - ξ ^ 2 / (2 * (a + 1) ^ 2) := by
  have hp : 0 < a := by linarith
  have hm : 0 < a - 1 := by linarith
  have hd : 0 < a ^ 2 + ξ ^ 2 := by positivity
  have hk : 0 ≤ 2 * a ^ 2 - 1 := by nlinarith [sq_nonneg (a - 1)]
  unfold loss
  field_simp
  nlinarith [mul_nonneg (sq_nonneg ξ) hk,
    mul_nonneg (mul_nonneg (sq_nonneg ξ) (sq_nonneg ξ)) (sq_nonneg a)]

/-- All omitted modes up to any later cutoff have total loss at most
ξ² / [2 (λ_M - 1)²]. The sharper estimate retains the final endpoint. -/
theorem finite_tail_bound {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (ξ : ℝ) :
    0 ≤ ∑ j ∈ Finset.range N, loss (rate (M + j)) ξ ∧
    ∑ j ∈ Finset.range N, loss (rate (M + j)) ξ ≤
      ξ ^ 2 / (2 * (rate M - 1) ^ 2) - ξ ^ 2 / (2 * (rate (M + N) - 1) ^ 2) := by
  constructor
  · exact Finset.sum_nonneg fun j _ => loss_nonneg (rate_pos _) ξ
  · induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_succ, rate_succ]
      have hindex : 1 ≤ M + n := by omega
      have hcast : (1 : ℝ) ≤ (M + n : ℕ) := by exact_mod_cast hindex
      have ha : 1 < rate (M + n) := by unfold rate; linarith
      have h := loss_le_difference ha ξ
      have he : rate (M+n) + 2 - 1 = rate (M+n) + 1 := by ring
      rw [he]
      linarith

end
end Unification.WeilOscillatorResponse
