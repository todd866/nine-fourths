import Unification.ShadowClosure
import Mathlib.Tactic

/-!
# What a pooled clock protein measurement can resolve

Two nuclear compartments retain fractions a and b of their initial
amounts. A net transfer q times the initial difference moves between
them. For amounts take 0 ≤ q ≤ min a b and max a b ≤ 1. For signed
deviations the identities hold without those bounds. This is a short
exchange interval without new synthesis. It does not generate a clock.
-/

noncomputable section
namespace CellBio.Fungi.ClockExchange

def step (a b q : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a * p.1 - q * (p.1 - p.2), b * p.2 + q * (p.1 - p.2))
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

def pooled : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

variable (a b q : ℝ) (p : ℝ × ℝ)

theorem cancellation : pooled (step a b q p) = a * p.1 + b * p.2 := by
  change a * p.1 - q * (p.1 - p.2) + (b * p.2 + q * (p.1 - p.2)) = _
  ring

/-- Apply the physics library's criterion to the invisible redistribution. -/
theorem closed_iff :
    (∃ F : ℝ → ℝ, ∀ x, pooled (step a b q x) = F (pooled x)) ↔ a = b := by
  rw [Unification.ShadowClosure.exact_shadow_iff_ker_invariant]
  constructor
  · intro h
    have e := LinearMap.mem_ker.mp (h (1, -1) (by
      apply LinearMap.mem_ker.mpr
      change (1 : ℝ) + -1 = 0
      ring))
    rw [cancellation] at e
    change a * 1 + b * -1 = 0 at e
    linarith
  · rintro rfl d hd
    apply LinearMap.mem_ker.mpr
    rw [cancellation, ← mul_add]
    exact mul_eq_zero_of_right _ (LinearMap.mem_ker.mp hd)

/-- An identical pooled trace permits both persistent and vanishing contrasts. -/
theorem contrast (n : ℕ) :
    let x := (step a a q)^[n] p
    pooled x = a ^ n * pooled p ∧ x.1 - x.2 = (a - 2*q) ^ n * (p.1 - p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', pow_succ]
    constructor
    · rw [cancellation, ← mul_add]
      change a * pooled ((step a a q)^[n] p) = _
      rw [ih.1]
      ring
    · generalize (step a a q)^[n] p = y at *
      change a * y.1 - q * (y.1 - y.2) - (a * y.2 + q * (y.1 - y.2)) = _
      linear_combination (a - 2*q) * ih.2

/-- With unequal known retention, two pooled readings recover the first amount. -/
theorem recover (h : a ≠ b) :
    (pooled (step a b q p) - b * pooled p) / (a - b) = p.1 := by
  rw [cancellation, div_eq_iff (sub_ne_zero.mpr h)]
  change a * p.1 + b * p.2 - b * (p.1 + p.2) = _
  ring

/-- The first possible effect of changing exchange on the total. -/
theorem delayed_effect (r : ℝ) :
    pooled (step a b q (step a b q p)) - pooled (step a b r (step a b r p)) =
      (b - a) * (q - r) * (p.1 - p.2) := by
  rw [cancellation, cancellation]
  simp only [step, LinearMap.coe_mk, AddHom.coe_mk]
  ring

#print axioms cancellation
#print axioms closed_iff
#print axioms contrast
#print axioms recover
#print axioms delayed_effect

end CellBio.Fungi.ClockExchange
