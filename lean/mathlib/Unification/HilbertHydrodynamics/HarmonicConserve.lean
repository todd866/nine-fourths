import Unification.HilbertHydrodynamics.ResonantGate

/-!
# Phase matching and tangency to energy spheres

The two complex coefficients of the resonant terms are related by
energy conservation. The remaining coefficient is free.
-/

noncomputable section
namespace HilbertSpine.Harmonic

open scoped ComplexConjugate

def Tangent (f : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∀ a b : ℂ, (conj a * (f (a, b)).1 + conj b * (f (a, b)).2).re = 0

def law (g : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (-(conj g) * conj v.1 * v.2, g * v.1 ^ 2)

theorem conserve_iff (c d : ℂ) :
    Tangent (fun v : ℂ × ℂ => (c * conj v.1 * v.2, d * v.1 ^ 2)) ↔
      c = -(conj d) := by
  constructor
  · intro h
    have h₁ := h 1 1
    have hᵢ := h 1 Complex.I
    simp [Complex.mul_re] at h₁ hᵢ
    apply Complex.ext <;> simp only [Complex.neg_re, Complex.conj_re,
      Complex.neg_im, Complex.conj_im] <;> linarith
  · intro hc a b
    rw [hc]
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring

theorem law_tangent (g : ℂ) : Tangent (law g) := by
  exact (conserve_iff (-(conj g)) g).2 rfl

theorem law_rotation (g u : ℂ) (hu : ‖u‖ = 1) (a b : ℂ) :
    law g (u * a, u ^ 2 * b) =
      (u * (law g (a, b)).1, u ^ 2 * (law g (a, b)).2) := by
  have hunit : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  apply Prod.ext
  · simp only [law, map_mul]
    linear_combination -conj g * conj a * u * b * hunit
  · simp only [law]
    ring

def imagInvariantDerivative (a b da db : ℂ) : ℝ :=
  (2 * a * da * conj b + a ^ 2 * conj db).im

theorem law_imagInvariant (a b : ℂ) :
    imagInvariantDerivative a b (law 1 (a, b)).1 (law 1 (a, b)).2 = 0 := by
  simp [imagInvariantDerivative, law, pow_two, Complex.mul_re, Complex.mul_im]
  ring

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.conserve_iff
#print axioms HilbertSpine.Harmonic.law_tangent
#print axioms HilbertSpine.Harmonic.law_rotation
#print axioms HilbertSpine.Harmonic.law_imagInvariant
