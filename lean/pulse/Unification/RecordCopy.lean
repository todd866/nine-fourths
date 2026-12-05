import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Exact copying of records

An exact copy takes a unit blank record and sends the input and blank to two copies of the
input. The tensor product describes two record slots within the same system.
-/

namespace Unification.RecordCopy

open scoped InnerProductSpace TensorProduct

/-- The space of records with `n` complex coordinates. -/
abbrev RecordSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}
variable {U : RecordSpace n ⊗[ℂ] RecordSpace n →ₗᵢ[ℂ] RecordSpace n ⊗[ℂ] RecordSpace n}

/-- The exact copying hypothesis for `ψ` with blank record `e`. -/
def Copies
    (U : RecordSpace n ⊗[ℂ] RecordSpace n →ₗᵢ[ℂ] RecordSpace n ⊗[ℂ] RecordSpace n)
    (e ψ : RecordSpace n) : Prop :=
  U (ψ ⊗ₜ[ℂ] e) = ψ ⊗ₜ[ℂ] ψ

private theorem inner_eq_zero_or_one_of_copies {e ψ φ : RecordSpace n} (he : ‖e‖ = 1)
    (hψ : Copies U e ψ) (hφ : Copies U e φ) : ⟪ψ, φ⟫_ℂ = 0 ∨ ⟪ψ, φ⟫_ℂ = 1 := by
  simp only [Copies] at hψ hφ
  have hsquare : ⟪ψ, φ⟫_ℂ * ⟪ψ, φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
    simpa only [hψ, hφ, TensorProduct.inner_tmul,
      inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) he, mul_one] using
      U.inner_map_map (ψ ⊗ₜ[ℂ] e) (φ ⊗ₜ[ℂ] e)
  by_cases hzero : ⟪ψ, φ⟫_ℂ = 0
  · exact Or.inl hzero
  · exact Or.inr ((mul_eq_left₀ hzero).mp hsquare)

/-- Two records copied by the same linear isometry from the same unit blank have overlap
zero or of norm one. -/
theorem no_cloning {e ψ φ : RecordSpace n} (he : ‖e‖ = 1)
    (hψ : Copies U e ψ) (hφ : Copies U e φ) : ⟪ψ, φ⟫_ℂ = 0 ∨ ‖⟪ψ, φ⟫_ℂ‖ = 1 :=
  (inner_eq_zero_or_one_of_copies he hψ hφ).imp_right fun h => by rw [h, norm_one]

/-- Any two unit records copied by one isometry from a common unit blank are orthogonal or
agree up to a phase. With exact copy equations the phase in the second case can be `1`. -/
theorem copyable_set_orthogonal {e : RecordSpace n} (he : ‖e‖ = 1)
    {s : Set (RecordSpace n)} (hunit : ∀ ψ ∈ s, ‖ψ‖ = 1) (hcopy : ∀ ψ ∈ s, Copies U e ψ) :
    ∀ ⦃ψ φ⦄, ψ ∈ s → φ ∈ s → ⟪ψ, φ⟫_ℂ = 0 ∨ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  intro ψ φ hψ hφ
  apply (inner_eq_zero_or_one_of_copies he (hcopy ψ hψ) (hcopy φ hφ)).imp_right
  intro h
  have heq :=
    (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℂ) (hunit ψ hψ) (hunit φ hφ)).mp h
  exact ⟨1, norm_one, by simpa only [one_smul] using heq.symm⟩

/-- A pairwise-orthogonal family of unit records is finite and has at most `n` members.

Reading: For a single copier, representatives of distinct copyable classes are orthogonal.
These pointer classes (Zurek's einselection) form a finite record code whose size is bounded
by the dimension of the record. -/
theorem copy_classes_finite {ι : Type*} {v : ι → RecordSpace n} (hv : Orthonormal ℂ v) :
    Finite ι ∧ Nat.card ι ≤ n := by
  have hlinear := hv.linearIndependent
  let : Finite ι := hlinear.finite
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨inferInstance, ?_⟩
  simpa [RecordSpace, Nat.card_eq_fintype_card] using hlinear.fintype_card_le_finrank

end Unification.RecordCopy

#print axioms Unification.RecordCopy.no_cloning
#print axioms Unification.RecordCopy.copyable_set_orthogonal
#print axioms Unification.RecordCopy.copy_classes_finite
