import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Signed shear wavenumbers on the odd torus

Both the fluid spectral trace and the RH companion use this finite multiplicity.
The connection to the actual centered Laplacian is proved in ShearSpectralZeta.
-/

namespace Unification.ShearSpectralZeta

open scoped BigOperators

/-- The two signed copies of the positive frequency magnitudes up to `K`. -/
abbrev Mode (K : ℕ) := Fin K ⊕ Fin K

def magnitude {K : ℕ} : Mode K → ℕ := Sum.elim (fun i ↦ i.val + 1) (fun i ↦ i.val + 1)

/-- Half the multiplicity of magnitude `n` on the two signed shear branches. -/
def normalizedShearMultiplicity (K n : ℕ) : ℕ :=
  (∑ u : Mode K, if magnitude u = n then 1 else 0) / 2

theorem normalizedShearMultiplicity_eq (K n : ℕ) :
    normalizedShearMultiplicity K n = if 1 ≤ n ∧ n ≤ K then 1 else 0 := by
  rw [normalizedShearMultiplicity, Fintype.sum_sum_type]
  simp only [magnitude, Sum.elim_inl, Sum.elim_inr]
  by_cases h : 1 ≤ n ∧ n ≤ K
  · let i : Fin K := ⟨n-1, by omega⟩
    have he (j : Fin K) : j.val + 1 = n ↔ j = i := by
      simp only [Fin.ext_iff, i]
      omega
    simp [he, h]
  · have he (j : Fin K) : j.val + 1 ≠ n := by omega
    simp [he, h]

end Unification.ShearSpectralZeta
