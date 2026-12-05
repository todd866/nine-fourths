import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Prime aliases of an integer winding matrix

For a square matrix of integer phase windings, reduction modulo `p` records
the effect of the map on the `p`-torsion of a torus. An alias is a nonzero
torsion label whose winding coordinates all reduce to zero. A finite set of
distinct prime aliases yields a lower bound on the absolute determinant when
the winding map has full rank.
-/

namespace Unification.WindingAlias

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonzero displacement on the `p`-torsion grid produces zero in all
recorded winding coordinates. -/
def HasAlias (A : Matrix ι ι ℤ) (p : ℕ) : Prop :=
  ∃ v : ι → ZMod p, v ≠ 0 ∧ (A.map fun a ↦ (a : ZMod p)).mulVec v = 0

/-- A prime aliases a winding matrix exactly when it divides its determinant. -/
theorem hasAlias_iff_dvd_det (A : Matrix ι ι ℤ) {p : ℕ} (hp : p.Prime) :
    HasAlias A p ↔ (p : ℤ) ∣ A.det := by
  let : Fact p.Prime := ⟨hp⟩
  unfold HasAlias
  rw [Matrix.exists_mulVec_eq_zero_iff, ← Int.cast_det, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- At a composite modulus a kernel vector can have smaller order than the grid.
A unit coordinate witnesses the full order and forces the whole modulus,
including a measured prime power, to divide the determinant. -/
theorem modulus_dvd_det_of_unit_coordinate (A : Matrix ι ι ℤ) {m : ℕ}
    (v : ι → ZMod m) (hv : (A.map fun a ↦ (a : ZMod m)).mulVec v = 0)
    (i : ι) (hi : IsUnit (v i)) : (m : ℤ) ∣ A.det := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_det]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv hi.mem_nonZeroDivisors

/-- The product of distinct observed alias primes divides the absolute determinant,
including for a singular winding matrix. -/
theorem prod_alias_primes_dvd_natAbs_det (A : Matrix ι ι ℤ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (halias : ∀ p ∈ S, HasAlias A p) :
    (∏ p ∈ S, p) ∣ A.det.natAbs := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq)
  · intro p hp
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      ((hasAlias_iff_dvd_det A (hprime p hp)).mp (halias p hp)))

/-- With nonzero determinant, the alias-prime product is a lower bound on the
absolute determinant. -/
theorem prod_alias_primes_le_natAbs_det (A : Matrix ι ι ℤ) (hdet : A.det ≠ 0)
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (halias : ∀ p ∈ S, HasAlias A p) :
    (∏ p ∈ S, p) ≤ A.det.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hdet) (prod_alias_primes_dvd_natAbs_det A S hprime halias)

#print axioms hasAlias_iff_dvd_det
#print axioms modulus_dvd_det_of_unit_coordinate
#print axioms prod_alias_primes_dvd_natAbs_det
#print axioms prod_alias_primes_le_natAbs_det

end Unification.WindingAlias
