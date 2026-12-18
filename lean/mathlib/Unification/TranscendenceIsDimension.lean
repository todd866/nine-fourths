import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Transcendence as infinite-dimensional adjunction

Over ℚ, a scalar is transcendental exactly when the field it generates is an infinite-dimensional
extension: adjoining one new transcendental direction is adjoining an infinite-dimensional vector
space over ℚ. Almost every real number is transcendental (cardinality and measure arguments in
classical mathematics); the mathematical content here is which **named** constants are.

Finite ℚ-linear independence of prime logarithms (`TimeLineHull.primeCombination_ne_zero`) is the
discrete clock side; transcendence of π and e is the analytic side Mathlib does not yet export as
theorems at this dependency pin.

**THESIS.** Transcendental constants encode the joining of infinite-dimensional systems: exp is the
homomorphism from additive time to multiplicative phase, with π as its period on the circle.
-/

namespace Unification.TranscendenceIsDimension

open IntermediateField Set

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- **THEOREM.** Over ℚ, transcendence is infinite dimension of the simple adjunction field. -/
theorem transcendental_iff_adjoin_infinite (α : L) :
    Transcendental ℚ α ↔
      ¬ FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) := by
  classical
  set E := IntermediateField.adjoin ℚ ({α} : Set L)
  constructor
  · rintro htr hfin
    haveI : FiniteDimensional ℚ E := hfin
    have hint : IsIntegral ℚ (AdjoinSimple.gen ℚ α) :=
      IsIntegral.of_finite (R := ℚ) (x := AdjoinSimple.gen ℚ α)
    have halg : IsAlgebraic ℚ α := by
      have hintL : IsIntegral ℚ α := by
        simpa [AdjoinSimple.coe_gen (F := ℚ) (E := L) α] using
          (IntermediateField.coe_isIntegral_iff (S := E)).2 hint
      exact (isAlgebraic_iff_isIntegral (K := ℚ) (A := L)).2 hintL
    exact htr halg
  · intro hnf
    simp only [Transcendental]
    intro halg
    exact hnf (adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg))

/-- **COROLLARY.** Algebraic over ℚ iff the adjunction is finite-dimensional. -/
theorem isAlgebraic_iff_adjoin_finite (α : L) :
    IsAlgebraic ℚ α ↔ FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) :=
  ⟨fun hx => adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hx),
    fun hfin => by
      haveI := hfin
      set E := IntermediateField.adjoin ℚ ({α} : Set L)
      have hint : IsIntegral ℚ (AdjoinSimple.gen ℚ α) :=
        IsIntegral.of_finite (R := ℚ) (x := AdjoinSimple.gen ℚ α)
      have hintL : IsIntegral ℚ α := by
        simpa [AdjoinSimple.coe_gen (F := ℚ) (E := L) α] using
          (IntermediateField.coe_isIntegral_iff (S := E)).2 hint
      exact (isAlgebraic_iff_isIntegral (K := ℚ) (A := L)).2 hintL⟩

/-- **COROLLARY.** Algebraic degree agrees with ℚ-module rank of `ℚ⟮α⟯`. -/
theorem isAlgebraic_finrank_eq_natDegree (α : L) (hx : IsAlgebraic ℚ α) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) = (minpoly ℚ α).natDegree :=
  IntermediateField.adjoin.finrank (isAlgebraic_iff_isIntegral.mp hx)

/-- **THEOREM.** If π is transcendental over ℚ, adjoining π is infinite-dimensional. -/
theorem pi_adjoin_infinite (hπ : Transcendental ℚ Real.pi) :
    ¬ FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ)) :=
  (transcendental_iff_adjoin_infinite (α := Real.pi)).mp hπ

/-- **THEOREM.** If `exp 1` is transcendental over ℚ, adjoining it is infinite-dimensional. -/
theorem exp_one_adjoin_infinite (he : Transcendental ℚ (Real.exp 1)) :
    ¬ FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ)) :=
  (transcendental_iff_adjoin_infinite (α := Real.exp 1)).mp he

/-- **THEOREM.** Complex exp turns addition into multiplication (`Complex.exp_add`). -/
theorem exp_add_to_mul (x y : ℂ) : Complex.exp (x + y) = Complex.exp x * Complex.exp y :=
  Complex.exp_add x y

/-- **THEOREM.** Real exp turns addition into multiplication (`Real.exp_add`). -/
theorem exp_add_to_mul_real (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y :=
  Real.exp_add x y

/-- **THEOREM.** `exp(2πi) = 1` (`Complex.exp_two_pi_mul_I`): exp is the joint, π its period. -/
theorem exp_two_pi_I : Complex.exp (2 * Real.pi * Complex.I) = 1 :=
  Complex.exp_two_pi_mul_I

/-!
## Named hypotheses (not in this Mathlib pin)

Lindemann–Weierstrass implies `Transcendental ℚ Real.pi` and `Transcendental ℚ (exp 1)`. No
theorem under those names is available here; pass them explicitly to the lemmas above.
-/

/-!
## Open: prime half-turns

For primes `p < q`, the half-turn rate `π / log(q/p)` is expected to be transcendental: if it
were an algebraic `β`, then `(q/p)^(iβ) = e^(iπ) = -1`, contradicting the Gelfond–Schneider
theorem (`a^b` is transcendental for algebraic `a ≠ 0, 1` and algebraic irrational `b`).
Gelfond–Schneider is not in this Mathlib pin; the derivation is left for a later module that
states the general theorem as a named hypothesis and proves the consequence from it.
-/

end Unification.TranscendenceIsDimension