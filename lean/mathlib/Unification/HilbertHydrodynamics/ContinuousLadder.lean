import Unification.BitFromIt.FiniteLifts

/-!
# Simultaneous nearest-neighbor transfer on real ℓ²

Both products belong to ℓ². Their pairing with the state is the
same absolutely convergent series after shifting one index.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts
open scoped RealInnerProductSpace

theorem series_energy (x : l2) : HasSum (fun n => x n ^ 2) (‖x‖ ^ 2) := by
  simpa [Real.norm_eq_abs, sq_abs] using lp.hasSum_norm (p := 2) (by norm_num) x

theorem entry_le (x : l2) (n : ℕ) : |x n| ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x n

def incoming (x y : l2) : ℕ → ℝ
  | 0 => 0
  | n+1 => x n * y n

def outgoing (x y : l2) (n : ℕ) := x n * y (n+1)

theorem products_bound (x y : l2) (j : ℕ → ℕ) :
    Summable (fun n => (x n * y (j n)) ^ 2) ∧
    ∑' n, (x n * y (j n)) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
  have b := (series_energy x).mul_right (‖y‖ ^ 2)
  have c (n : ℕ) : (x n * y (j n)) ^ 2 ≤ x n ^ 2 * ‖y‖ ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((entry_le y _).trans (le_abs_self _)))
      (sq_nonneg _)
  have a := Summable.of_nonneg_of_le (fun n => sq_nonneg _) c b.summable
  exact ⟨a, by rw [mul_pow, ← b.tsum_eq]; exact a.tsum_le_tsum c b.summable⟩

theorem incoming_bound (x y : l2) :
    Summable (fun n => incoming x y n ^ 2) ∧
    ∑' n, incoming x y n ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
  have h := products_bound x y id
  have a : Summable (fun n => incoming x y n ^ 2) := (summable_nat_add_iff 1).mp h.1
  refine ⟨a, ?_⟩
  rw [a.tsum_eq_zero_add, incoming, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact h.2

def squareLift (f : ℕ → ℝ) (hf : Summable (fun n => f n ^ 2)) : l2 :=
  ⟨f, memℓp_gen (by simpa [Real.norm_eq_abs, sq_abs] using hf)⟩

theorem squareLift_bound {f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Summable (fun n => f n ^ 2) ∧ ∑' n, f n ^ 2 ≤ r ^ 2) :
    ‖squareLift f h.1‖ ≤ r := by
  have e := (series_energy (squareLift f h.1)).tsum_eq
  exact le_of_sq_le_sq (e ▸ h.2) hr

def inflow (x y : l2) : l2 := squareLift _ (incoming_bound x y).1
def outflow (x y : l2) : l2 := squareLift _ (products_bound x y Nat.succ).1
def exchange (x y : l2) : l2 := inflow x y - outflow x y
def velocity (x : l2) := exchange x x

theorem exchange_bound (x y : l2) : ‖exchange x y‖ ≤ 2 * (‖x‖ * ‖y‖) := by
  have hp := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (squareLift_bound hp (incoming_bound x y))
    (squareLift_bound hp (products_bound x y Nat.succ)))

theorem exchange_apply (x y : l2) (n : ℕ) :
    exchange x y n = incoming x y n - x n * y (n+1) := rfl

theorem velocity_scale (c : ℝ) (x : l2) : velocity (c • x) = (c ^ 2) • velocity x := by
  apply lp.ext
  funext n
  cases n <;> simp only [velocity, exchange_apply, incoming, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] <;> ring

theorem velocity_difference (x y : l2) :
    velocity x - velocity y = exchange (x-y) x + exchange y (x-y) := by
  apply lp.ext
  funext n
  cases n <;> simp only [velocity, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply,
    exchange_apply, incoming] <;> ring

theorem velocity_bound (x y : l2) :
    ‖velocity x - velocity y‖ ≤ 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  rw [velocity_difference]
  refine (norm_add_le _ _).trans ((add_le_add (exchange_bound _ _) (exchange_bound _ _)).trans ?_)
  exact le_of_eq (by ring)

theorem velocity_tangent (x : l2) : ⟪x, velocity x⟫ = 0 := by
  rw [velocity, exchange, inner_sub_right, sub_eq_zero]
  have a : HasSum (fun n => x n * incoming x x n) ⟪x, inflow x x⟫ := by
    simpa only [RCLike.inner_apply', conj_trivial] using!
      (lp.hasSum_inner (𝕜 := ℝ) x (inflow x x))
  have b : HasSum (fun n => x n * (x n * x (n+1))) ⟪x, outflow x x⟫ := by
    simpa only [RCLike.inner_apply', conj_trivial] using!
      (lp.hasSum_inner (𝕜 := ℝ) x (outflow x x))
  rw [← a.tsum_eq, ← b.tsum_eq, a.summable.tsum_eq_zero_add, incoming, mul_zero, zero_add]
  apply tsum_congr
  intro n
  rw [incoming]
  ring

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.series_energy
#print axioms HilbertSpine.Harmonic.entry_le
#print axioms HilbertSpine.Harmonic.products_bound
#print axioms HilbertSpine.Harmonic.incoming_bound
#print axioms HilbertSpine.Harmonic.squareLift_bound
#print axioms HilbertSpine.Harmonic.exchange_bound
#print axioms HilbertSpine.Harmonic.exchange_apply
#print axioms HilbertSpine.Harmonic.velocity_scale
#print axioms HilbertSpine.Harmonic.velocity_difference
#print axioms HilbertSpine.Harmonic.velocity_bound
#print axioms HilbertSpine.Harmonic.velocity_tangent
