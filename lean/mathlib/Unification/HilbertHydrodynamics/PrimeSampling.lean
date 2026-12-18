import Unification.PrimePhaseCycles
import Unification.HilbertHydrodynamics.Bath

/-!
# A common sampling interval for prime oscillators

A whole turn of any one reference prime separates the complex phases
of all the primes. The reference itself samples to one.
-/

noncomputable section
namespace HilbertSpine.Observation
open Unification.Primes Unification.PrimePhaseCycles Bath

def period (r : Nat.Primes) := 2 * Real.pi / modeEnergy r

theorem period_pos (r : Nat.Primes) : 0 < period r :=
  div_pos (by positivity) (modeEnergy_pos r)

def node (r p : Nat.Primes) := rotor (period r) (modeEnergy p)

theorem separated (r : Nat.Primes) : Function.Injective (node r) := by
  intro p q he
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hh := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at hh
  have turn : period r * modeEnergy r = 2 * Real.pi :=
    div_mul_cancel₀ _ (modeEnergy_pos r).ne'
  have rel : modeEnergy q - modeEnergy p - (k : ℝ) * modeEnergy r = 0 := by
    apply (mul_eq_zero.mp (show period r * _ = 0 from ?_)).resolve_left (period_pos r).ne'
    linear_combination hh - (k : ℝ) * turn
  let v : Nat.Primes →₀ ℤ := Finsupp.single q 1 - Finsupp.single p 1 - Finsupp.single r k
  have hv : Finsupp.linearCombination ℤ modeEnergy v = 0 := by
    simpa only [v, map_sub, Finsupp.linearCombination_single, one_smul, zsmul_eq_mul] using rel
  have hli := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr modeEnergy_linearIndependent
  have hz := linearIndependent_iff.mp hli v hv
  by_contra hpq
  by_cases hrp : r = p
  · have h := DFunLike.congr_fun hz q
    simp [v, hrp, hpq] at h
  · have h := DFunLike.congr_fun hz p
    simp [v, hrp, Ne.symm hpq] at h

theorem sample (r p : Nat.Primes) (k : ℕ) :
    rotor (k * period r) (modeEnergy p) = node r p ^ k := by
  unfold node rotor
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end HilbertSpine.Observation

#print axioms HilbertSpine.Observation.period_pos
#print axioms HilbertSpine.Observation.separated
#print axioms HilbertSpine.Observation.sample
