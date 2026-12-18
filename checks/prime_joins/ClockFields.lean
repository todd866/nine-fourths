import PrimeJoins
import Unification.TranscendenceIsDimension
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Individual clock fields and a redundant interval

The independence inputs are explicit. The triangle needs no independence input.
-/

namespace PrimeJoins
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Exponential
open Unification.TranscendenceIsDimension IntermediateField

private theorem real_of_complex {x : ℝ} (h : Transcendental qbar (x : ℂ)) :
    Transcendental ℚ x :=
  fun hx => (h.of_tower_top ℚ) (hx.algHom Complex.ofRealHom.toRatAlgHom)

theorem pi_field (h : PiAndPrimeLogs) :
    ¬ FiniteDimensional ℚ (adjoin ℚ ({Real.pi} : Set ℝ)) := by
  apply pi_adjoin_infinite
  apply real_of_complex
  unfold PiAndPrimeLogs at h
  exact h.transcendental none

theorem exp_one_field (he : ExpOverLog) :
    ¬ FiniteDimensional ℚ (adjoin ℚ ({Real.exp 1} : Set ℝ)) := by
  apply exp_one_adjoin_infinite
  apply real_of_complex
  rw [Complex.ofReal_exp, Complex.ofReal_one]
  exact (he 1 one_ne_zero).of_tower_top qbar

theorem half_field (h : PiAndPrimeLogs) {p q : Nat.Primes} (hne : q ≠ p) :
    ¬ FiniteDimensional ℚ
      (adjoin ℚ ({Real.pi / (Real.log (q.val : ℝ) - Real.log (p.val : ℝ))} : Set ℝ)) := by
  apply (transcendental_iff_adjoin_infinite _).mp
  apply real_of_complex
  rw [← half_real]
  exact half_transcendental h hne

/-- Two successive intervals generate a field containing the closing interval. -/
theorem closing_interval (p q r : Nat.Primes) :
    half p r ∈ adjoin ℚ ({half p q, half q r} : Set ℂ) := by
  let K := adjoin ℚ ({half p q, half q r} : Set ℂ)
  have a : half p q ∈ K := subset_adjoin _ _ (by simp)
  have b : half q r ∈ K := subset_adjoin _ _ (by simp)
  have c := K.inv_mem (K.add_mem (K.inv_mem a) (K.inv_mem b))
  rwa [triangle, inv_inv] at c

end PrimeJoins

#print axioms PrimeJoins.pi_field
#print axioms PrimeJoins.exp_one_field
#print axioms PrimeJoins.half_field
#print axioms PrimeJoins.closing_interval
