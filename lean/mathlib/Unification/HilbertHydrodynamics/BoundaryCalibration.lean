import Unification.HilbertHydrodynamics.BoundaryReadout
import Unification.HilbertHydrodynamics.BoundaryThreshold

/-!
# One independent population reading fixes the prime scale

In the sampled rotating frame the energy update is independent of the
base prime. The inverse-frequency weighted population supplies a scale.
A whole future trace and one population reading identify an aligned
preparation and its prime. Finite traces still have sign ambiguities
even when the initial population and every modal energy are given.
-/

noncomputable section
namespace HilbertSpine.Harmonic

theorem scaled_population (p q : Nat.Primes) (x : Ladder) :
    Real.log p.val * population p x = Real.log q.val * population q x := by
  unfold population
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro j
  have scale (r : Nat.Primes) :
      Real.log r.val * (freq r (2*j))⁻¹ = ((2:ℝ)^(2*j))⁻¹ := by
    have hr : 0 < Real.log (r.val : ℝ) := Real.log_pos (by exact_mod_cast r.property.one_lt)
    have e : freq r (2*j) = 2^(2*j) * Real.log r.val := by simp [freq, Real.log_pow]
    rw [e]
    field_simp
  rw [← mul_assoc, ← mul_assoc, scale p, scale q]

theorem population_pos (p : Nat.Primes) {x : Ladder} {E : ℝ}
    (he : Energy x E) (h₀ : 0 < (x 0).1) : 0 < population p x := by
  have ht := (population_finite p he).le_tsum 0
    (fun j _ => mul_nonneg (inv_nonneg.mpr (freq_pos p (2*j)).le) (profile_bounds x j).1)
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (freq_pos p (2*0)))
    (show 0 < profile x 0 by unfold profile; positivity)) ht

theorem calibrate {x : Ladder} {E : ℝ} (he : Energy x E) (h₀ : 0 < (x 0).1)
    {p q : Nat.Primes} (h : population p x = population q x) : p = q := by
  have e := scaled_population p q x
  rw [← h] at e
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hs : (p.val : ℝ) = q.val :=
    Real.log_injOn_pos hp hq (mul_right_cancel₀ (population_pos p he h₀).ne' e)
  exact Subtype.ext (by exact_mod_cast hs)

theorem joint_identification {x y : Ladder} {E F : ℝ} (hx : Energy x E) (hy : Energy y F)
    (ha : Aligned x) (hx₀ : 0 < (x 0).1) (hy₀ : 0 ≤ (y 0).1)
    {p q : Nat.Primes} (h : ∀ n, readEnergy x n = readEnergy y n)
    (hn : population p x = population q y) : x = y ∧ p = q := by
  have e := identify hx hy ha hx₀ hy₀ h
  rw [← e] at hn
  exact ⟨e, calibrate hx hx₀ hn⟩

theorem finite_sign_test (p : Nat.Primes) (k : ℕ) :
    population p reference = population p (switchSign k) ∧
    RecordEq reference (switchSign k) k ∧
    readEnergy reference (k+1) ≠ readEnergy (switchSign k) (k+1) := by
  refine ⟨?_, sign_arrival k⟩
  unfold population
  apply tsum_congr
  intro j
  unfold profile
  rw [((sign_same k).2 j).1, ((sign_same k).2 j).2]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.scaled_population
#print axioms HilbertSpine.Harmonic.population_pos
#print axioms HilbertSpine.Harmonic.calibrate
#print axioms HilbertSpine.Harmonic.joint_identification
#print axioms HilbertSpine.Harmonic.finite_sign_test
