import Mathlib.Algebra.Group.Nat.Even
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Isostatic jamming

Maxwell counting for frictionless packings uses a rank bound for linear maps
with kernel dimension `globalMotions d`. The count does not establish geometric rigidity.

The formal bound `d * N ≤ C + globalMotions d` applies to any linear map from
dimension `d * N` to dimension `C` with the prescribed kernel dimension.
-/

namespace Unification.Jamming.Isostatic

open Module

variable {K : Type*} [Field K]

/-- Dimension of the rigid motions in `d` dimensions: `d` translations together with
`d * (d - 1) / 2` rotations. -/
def globalMotions (d : ℕ) : ℕ :=
  d * (d + 1) / 2

lemma two_mul_globalMotions (d : ℕ) : 2 * globalMotions d = d * (d + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self d)

lemma globalMotions_eq_translations_add_rotations (d : ℕ) :
    globalMotions d = d + d * (d - 1) / 2 := by
  have hmul : d * (d - 1) + d = d * d := by
    have hle : d ≤ d * d := by
      cases d with
      | zero => exact Nat.zero_le _
      | succ n =>
        conv_lhs => rw [← Nat.mul_one (n + 1)]
        exact Nat.mul_le_mul_left (n + 1) (Nat.le_add_left 1 n)
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel hle]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_globalMotions]
  conv_rhs => rw [Nat.mul_add, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self d)]
  calc
    d * (d + 1) = d * d + d := by rw [Nat.mul_add, Nat.mul_one]
    _ = d * (d - 1) + d + d := by rw [← hmul]
    _ = d * (d - 1) + 2 * d := by rw [Nat.add_assoc, ← Nat.two_mul]
    _ = 2 * d + d * (d - 1) := Nat.add_comm _ _

lemma globalMotions_two : globalMotions 2 = 3 := by decide

lemma globalMotions_three : globalMotions 3 = 6 := by decide

/-- The counting convention defines isostatic coordination by `Z_iso = 2d`. -/
def isoCoordination (d : ℕ) : ℕ :=
  2 * d

lemma iso_contactCount (N d : ℕ) : N * isoCoordination d / 2 = d * N := by
  rw [isoCoordination, show N * (2 * d) = 2 * (d * N) by ring]
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)

lemma contactCount_exact (N Z : ℕ) (hE : Even (N * Z)) : 2 * (N * Z / 2) = N * Z :=
  Nat.two_mul_div_two_of_even hE

/-- Exact handshake between excess coordination and excess contacts. -/
lemma excess_contact_count (N d Z : ℕ) (hZ : 2 * d ≤ Z) (hE : Even (N * Z)) :
    N * Z / 2 - d * N = N * (Z - 2 * d) / 2 := by
  have hprod : N * (2 * d) = 2 * (d * N) := by ring
  have hle : d * N ≤ N * Z / 2 :=
    Nat.le_of_mul_le_mul_left
      (by
        rw [contactCount_exact N Z hE, ← hprod]
        exact Nat.mul_le_mul_left N hZ)
      (by decide : 0 < 2)
  have hleft : 2 * (N * Z / 2 - d * N) = N * (Z - 2 * d) := by
    have _ : (N * Z / 2 - d * N) + d * N = N * Z / 2 := Nat.sub_add_cancel hle
    rw [Nat.mul_sub_left_distrib, contactCount_exact N Z hE, ← hprod]
    exact (Nat.mul_sub_left_distrib N Z (2 * d)).symm
  have hdiv : 2 ∣ N * (Z - 2 * d) := by
    rw [← hleft]
    exact dvd_mul_right _ _
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    (hleft.trans (Nat.mul_div_cancel' hdiv).symm)

/-- Rank of a rigidity matrix is at most its number of contacts. -/
theorem rigidityMatrix_rank_le_contacts {d N C : ℕ}
    (R : (Fin (d * N) → K) →ₗ[K] (Fin C → K)) :
    finrank K (LinearMap.range R) ≤ C := by
  simpa [Module.finrank_fin_fun K] using (LinearMap.range R).finrank_le

/-- Rank-nullity for a rigidity matrix: rank plus kernel dimension equals `d * N`. -/
theorem rigidityMatrix_rank_nullity {d N C : ℕ}
    (R : (Fin (d * N) → K) →ₗ[K] (Fin C → K)) :
    finrank K (LinearMap.range R) + finrank K (LinearMap.ker R) = d * N := by
  simpa [Module.finrank_fin_fun K] using R.finrank_range_add_finrank_ker

/-- For a linear map from dimension `d * N` to dimension `C`, assuming kernel dimension
`globalMotions d` gives the Maxwell bound `d * N ≤ C + globalMotions d`. -/
theorem maxwell_counting {d N C : ℕ}
    (R : (Fin (d * N) → K) →ₗ[K] (Fin C → K))
    (hrigid : finrank K (LinearMap.ker R) = globalMotions d) :
    d * N ≤ C + globalMotions d := by
  have hsum := rigidityMatrix_rank_nullity R
  have hrank := rigidityMatrix_rank_le_contacts R
  rw [hrigid] at hsum
  omega

/-- The same bound with integer coordination `Z`, with codomain dimension `N * Z / 2`.
Exactness of that division is the separate lemma `contactCount_exact`, which this
theorem does not assume. -/
theorem maxwell_coordination {d N Z : ℕ}
    (R : (Fin (d * N) → K) →ₗ[K] (Fin (N * Z / 2) → K))
    (hrigid : finrank K (LinearMap.ker R) = globalMotions d) :
    d * N ≤ N * Z / 2 + globalMotions d :=
  maxwell_counting R hrigid

/-- In three dimensions, a linear map with domain dimension `3 * N` and kernel dimension
six satisfies `3 * N ≤ N * Z / 2 + 6` when the codomain has dimension `N * Z / 2`.
This count uses natural division and needs no parity hypothesis. -/
theorem maxwell_three_dimensional {N Z : ℕ}
    (R : (Fin (3 * N) → K) →ₗ[K] (Fin (N * Z / 2) → K))
    (hrigid : finrank K (LinearMap.ker R) = 6) :
    3 * N ≤ N * Z / 2 + 6 := by
  simpa [globalMotions_three] using
    maxwell_counting R (by simpa [globalMotions_three] using hrigid)

/-- A square rigidity matrix on `Fin (d * N)` is injective if and only if it is surjective. -/
theorem isostatic_marginal {d N : ℕ}
    (R : (Fin (d * N) → K) →ₗ[K] (Fin (d * N) → K)) :
    Function.Injective R ↔ Function.Surjective R :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    rfl

/-- If `0 < d * N`, every linear map from dimension `d * N` to dimension `d * N - 1`
has kernel dimension at least 1. -/
theorem isostatic_remove_contact_rank_deficit {d N : ℕ} (hpos : 0 < d * N)
    (R : (Fin (d * N) → K) →ₗ[K] (Fin (d * N - 1) → K)) :
    1 ≤ finrank K (LinearMap.ker R) := by
  have hsum := rigidityMatrix_rank_nullity R
  have hrank := rigidityMatrix_rank_le_contacts R
  have hlt : d * N - 1 < d * N := Nat.sub_lt hpos (by decide)
  omega

/-- If `0 < d * N`, every linear map from dimension `d * N` to dimension `d * N - 1`
has a nontrivial kernel. -/
theorem isostatic_remove_contact_zero_mode {d N : ℕ} (hpos : 0 < d * N)
    (R : (Fin (d * N) → K) →ₗ[K] (Fin (d * N - 1) → K)) :
    LinearMap.ker R ≠ ⊥ :=
  Submodule.one_le_finrank_iff.mp (isostatic_remove_contact_rank_deficit hpos R)

/-- With no zero mode, the self-stress dimension is the excess of contacts over `d * N`. -/
theorem self_stress_dim {d N C : ℕ}
    (R : (Fin (d * N) → K) →ₗ[K] (Fin C → K))
    (hker : LinearMap.ker R = ⊥) :
    finrank K (LinearMap.ker R.dualMap) = C - d * N := by
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  have hpair := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range R)
  have hrn := R.finrank_range_add_finrank_ker
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun K] at hrn
  rw [hrn, Module.finrank_fin_fun K] at hpair
  omega

/-- With no zero mode, `Z ≥ Z_iso = 2d` and `Even (N * Z)`, the number of independent
self-stress states is `N * (Z - Z_iso) / 2`. -/
theorem self_stress_eq_excess {d N Z : ℕ}
    (hZ : isoCoordination d ≤ Z) (hE : Even (N * Z))
    (R : (Fin (d * N) → K) →ₗ[K] (Fin (N * Z / 2) → K))
    (hker : LinearMap.ker R = ⊥) :
    finrank K (LinearMap.ker R.dualMap) = N * (Z - isoCoordination d) / 2 := by
  rw [self_stress_dim R hker, excess_contact_count N d Z hZ hE, isoCoordination]

#print axioms Unification.Jamming.Isostatic.two_mul_globalMotions
#print axioms Unification.Jamming.Isostatic.globalMotions_eq_translations_add_rotations
#print axioms Unification.Jamming.Isostatic.globalMotions_two
#print axioms Unification.Jamming.Isostatic.globalMotions_three
#print axioms Unification.Jamming.Isostatic.iso_contactCount
#print axioms Unification.Jamming.Isostatic.contactCount_exact
#print axioms Unification.Jamming.Isostatic.excess_contact_count
#print axioms Unification.Jamming.Isostatic.rigidityMatrix_rank_le_contacts
#print axioms Unification.Jamming.Isostatic.rigidityMatrix_rank_nullity
#print axioms Unification.Jamming.Isostatic.maxwell_counting
#print axioms Unification.Jamming.Isostatic.maxwell_coordination
#print axioms Unification.Jamming.Isostatic.maxwell_three_dimensional
#print axioms Unification.Jamming.Isostatic.isostatic_marginal
#print axioms Unification.Jamming.Isostatic.isostatic_remove_contact_rank_deficit
#print axioms Unification.Jamming.Isostatic.isostatic_remove_contact_zero_mode
#print axioms Unification.Jamming.Isostatic.self_stress_dim
#print axioms Unification.Jamming.Isostatic.self_stress_eq_excess

end Unification.Jamming.Isostatic
