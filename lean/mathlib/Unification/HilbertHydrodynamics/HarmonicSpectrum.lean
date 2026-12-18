import Unification.HilbertHydrodynamics.HarmonicLabels
import Unification.HilbertHydrodynamics.HarmonicQuadratic
import Unification.HilbertHydrodynamics.HarmonicFlight
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# From prime occupation energies to the local generator

On each octave pair, covariance for all real times agrees with circle
covariance. Choosing a nonzero scale and a phase convention is an
additional calibration. The real sample agrees with the resonant mixer
on a blank upper mode when the lower amplitude supplies the control.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Bath Unification.Primes

theorem gas_label (p : Nat.Primes) (j : ℕ) :
    gasEnergy (Finsupp.single p (2^j)) = freq p j := by
  rw [gasEnergy_single, freq, Real.log_pow, modeEnergy]

def Matches (p : Nat.Primes) (j : ℕ) (F : PairSpace → PairSpace) : Prop :=
  ∀ (t : ℝ) (a b : ℂ),
    F (rotor t (freq p j) * a, rotor t (freq p (j+1)) * b) =
      (rotor t (freq p j) * (F (a,b)).1, rotor t (freq p (j+1)) * (F (a,b)).2)

theorem matches_iff (p : Nat.Primes) (j : ℕ) (F : PairSpace → PairSpace) :
    Matches p j F ↔ Covariant F := by
  constructor
  · intro h u hu a b
    let t := -Complex.arg u / freq p j
    have e : rotor t (freq p j) = u := by
      rw [rotor, show t * freq p j = -Complex.arg u from div_mul_cancel₀ _ (freq_pos p j).ne',
        neg_neg]
      simpa only [hu, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I u
    have k := h t a b
    rw [freq_rotor_square, e] at k
    exact k
  · intro h t a b
    rw [freq_rotor_square]
    exact h _ (rotor_norm _ _) a b

theorem generator (p : Nat.Primes) (j : ℕ) (F : PairSpace → PairSpace) :
    Quadratic F ∧ Matches p j F ∧ Tangent F ↔ ∃ g : ℂ, F = law g := by
  rw [matches_iff, classify_iff]

theorem calibrated {p : Nat.Primes} {j : ℕ} {F : PairSpace → PairSpace}
    (q : Quadratic F) (h : Matches p j F) (t : Tangent F) (g : (F (1,0)).2 = 1)
    (x y : ℝ) :
    F ((x : ℂ), (y : ℂ)) = (((-(x*y) : ℝ) : ℂ), ((x^2 : ℝ) : ℂ)) := by
  rw [classification q ((matches_iff p j F).mp h) t, g]
  exact real_law x y

theorem fresh_port (x : ℝ) :
    Scattering.mix (x : ℂ) ((x : ℂ), 0) = ((lower x 0 : ℂ), (upper x 0 : ℂ)) := by
  have hs : Scattering.scale (x : ℂ) = size x 0 := by
    simp [Scattering.scale, size, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Scattering.mix, hs, lower, upper, mul_zero, sub_zero, add_zero, zero_add]
  push_cast
  rw [sq]

/-- For a fixed lower amplitude, the phase of the upper amplitude
can reverse the sign of the next energy transfer. -/
theorem sign_test :
    (1:ℝ)^2 + (1:ℝ)^2 = (1:ℝ)^2 + (-1:ℝ)^2 ∧
    lower 1 1 ^ 2 < 1 ∧ 1 < lower 1 (-1) ^ 2 := by
  have h₁ := denom_pos 1 1
  have h₂ := denom_pos 1 (-1)
  have s₁ : 0 < size 1 1 := by unfold size; positivity
  have s₂ : size 1 (-1) < 2 := by nlinarith [size_sq 1 (-1)]
  simp only [lower, div_pow, one_pow]
  constructor
  · norm_num
  constructor
  · rw [div_lt_iff₀ (pow_pos h₁ 2)]
    nlinarith
  · rw [lt_div_iff₀ (pow_pos h₂ 2)]
    nlinarith

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.gas_label
#print axioms HilbertSpine.Harmonic.matches_iff
#print axioms HilbertSpine.Harmonic.generator
#print axioms HilbertSpine.Harmonic.calibrated
#print axioms HilbertSpine.Harmonic.fresh_port
#print axioms HilbertSpine.Harmonic.sign_test
