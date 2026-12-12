/-
Vendored in part from google-deepmind/formal-papers (PaperLib), Apache License 2.0,
path `PaperLib/Dynamics/Torus/KroneckerApprox.lean`, retrieved 2026-12-10.

Change needed to build it here. Upstream imports `PaperLib.Dynamics.Torus.KroneckerClosure`,
which imports another library (`TauCeti`) that this repository does not depend on. Only the
section on rational linear independence is kept. Its four theorems and their proofs are unchanged.
The two declarations they use from the missing import, `UnitAddTorus.IsNonResonantModZ` and
`UnitAddTorus.isNonResonantModZ_iff`, are reproduced unchanged from
`PaperLib/Dynamics/Torus/KroneckerClosure.lean`, with the section variable `d` they use there.
The sections on simultaneous approximation and on witnesses are left out: they rest on Kronecker's
orbit-density theorem for the torus, which is proved in `KroneckerClosure` with the missing
library. The imports are the two Mathlib imports of `KroneckerClosure` that this section needs.
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Simultaneous Kronecker Diophantine Approximation

Only the first part of the upstream module is kept: non-resonance of a frequency vector is
rational independence of the unit clock with that vector.

The vector is `θ : ι → ℝ` over a finite index type `ι`. Non-resonance means that no nonzero
integer combination of its entries is an integer. The upstream module goes on to derive
`ℕ`-multiplier and `ℤ`-multiplier approximation theorems from forward-orbit density on
`UnitAddTorus ι`; those are not part of this copy.

## Main declarations

- `UnitAddTorus.isNonResonantModZ_iff_linearIndependent_option`,
  `UnitAddTorus.isNonResonantModZ_of_linearIndependent_option`,
  `UnitAddTorus.isNonResonantModZ_iff_linearIndependent_cons_one`,
  `UnitAddTorus.isNonResonantModZ_of_linearIndependent_cons_one`
-/

@[expose] public section

namespace UnitAddTorus

variable {d : Type*} [Fintype d]

/-- A frequency vector `α : d → ℝ` over finite `d` is *non-resonant modulo `ℤ^d`* if
$\sum_{j \in d} \gamma_j \alpha_j \notin \mathbb{Z}$ for all nonzero $\gamma \in \mathbb{Z}^d$. -/
def IsNonResonantModZ (α : d → ℝ) : Prop :=
  ∀ γ : d → ℤ, γ ≠ 0 → ∀ m : ℤ, ∑ j : d, (γ j : ℝ) * α j ≠ (m : ℝ)

/-- Definitional equality for `UnitAddTorus.IsNonResonantModZ`. -/
lemma isNonResonantModZ_def (α : d → ℝ) :
    IsNonResonantModZ α = (∀ γ : d → ℤ, γ ≠ 0 → ∀ m : ℤ, ∑ j : d, (γ j : ℝ) * α j ≠ (m : ℝ)) := rfl

/-- Characterization of `UnitAddTorus.IsNonResonantModZ α` by non-integrality of all nontrivial
integer linear combinations of coordinates of `α`. -/
@[simp, grind =] lemma isNonResonantModZ_iff {α : d → ℝ} :
    IsNonResonantModZ α ↔ ∀ γ : d → ℤ, γ ≠ 0 → ∀ m : ℤ, ∑ j : d, (γ j : ℝ) * α j ≠ (m : ℝ) :=
  Iff.rfl

section LinearIndependence

variable {ι : Type*} [Fintype ι]

/-- Modulo-`ℤ` non-resonance of `θ : ι → ℝ` over a finite index type `ι` is equivalent to
`ℚ`-linear independence of the family `Option.elim' (1 : ℝ) θ` adjoining `1` to `θ`. -/
theorem isNonResonantModZ_iff_linearIndependent_option {θ : ι → ℝ} :
    IsNonResonantModZ θ ↔ LinearIndependent ℚ (Option.elim' (1 : ℝ) θ) := by
  classical
  rw [isNonResonantModZ_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hθ g hg
    let D : ℕ := ∏ x : Option ι, (g x).den
    let c : Option ι → ℤ := fun x ↦
      ((∏ y ∈ Finset.univ.erase x, (g y).den : ℕ) : ℤ) * (g x).num
    have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ (g x).den_pos
    have hDc : ∀ x : Option ι, (D : ℚ) * g x = (c x : ℚ) := fun x ↦ by
      dsimp [D, c]
      push_cast
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ x), mul_assoc, Rat.den_mul_eq_num]
    have hDcR : ∀ x : Option ι, (D : ℝ) * (g x : ℝ) = (c x : ℝ) := fun x ↦ by
      exact_mod_cast hDc x
    have hsum_zero : (c none : ℝ) + ∑ j : ι, (c (some j) : ℝ) * θ j = 0 := by
      have hmul : (D : ℝ) * ∑ x : Option ι, g x • Option.elim' (1 : ℝ) θ x = 0 := by
        rw [hg, mul_zero]
      rw [Fintype.sum_option, mul_add, Finset.mul_sum] at hmul
      simp only [Option.elim'_none, Option.elim'_some, Rat.smul_def, mul_one] at hmul
      have hterm : ∀ j : ι, (D : ℝ) * ((g (some j) : ℝ) * θ j) = (c (some j) : ℝ) * θ j :=
        fun j ↦ by rw [← mul_assoc, hDcR (some j)]
      simpa only [hDcR none, hterm] using hmul
    have hγ_zero : (fun j : ι ↦ c (some j)) = 0 := by
      by_contra hne
      exact hθ (fun j ↦ c (some j)) hne (-c none) (by push_cast; linarith)
    have hc_some : ∀ j : ι, c (some j) = 0 := fun j ↦ congr_fun hγ_zero j
    have hc_none : c none = 0 := by
      have h0 : (c none : ℝ) = 0 := by simpa [hc_some] using hsum_zero
      exact_mod_cast h0
    have hc_zero : ∀ x : Option ι, c x = 0 := fun x ↦ by
      cases x with
      | none => exact hc_none
      | some j => exact hc_some j
    intro x
    have hmul0 : (D : ℚ) * g x = 0 := by rw [hDc x, hc_zero x, Int.cast_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  · intro hli γ hγ m hm
    let g : Option ι → ℚ := Option.elim' (-m : ℚ) (fun j ↦ (γ j : ℚ))
    have hg_sum : ∑ x : Option ι, g x • Option.elim' (1 : ℝ) θ x = 0 := by
      rw [Fintype.sum_option]
      simp only [g, Option.elim'_none, Option.elim'_some, Rat.smul_def, mul_one, Rat.cast_neg,
        Rat.cast_intCast]
      linarith
    have hg_zero := hli g hg_sum
    exact hγ (funext fun j ↦ by
      have hj : (γ j : ℚ) = 0 := hg_zero (some j)
      exact_mod_cast hj)

/-- If `Option.elim' (1 : ℝ) θ` is `ℚ`-linearly independent over a finite index type `ι`, then
`θ : ι → ℝ` is non-resonant modulo `ℤ^ι`. -/
theorem isNonResonantModZ_of_linearIndependent_option {θ : ι → ℝ}
    (hθ : LinearIndependent ℚ (Option.elim' (1 : ℝ) θ)) : IsNonResonantModZ θ :=
  isNonResonantModZ_iff_linearIndependent_option.mpr hθ

/-- On `Fin k`, modulo-`ℤ` non-resonance of `θ : Fin k → ℝ` is equivalent to `ℚ`-linear
independence of `Fin.cons (1 : ℝ) θ : Fin (k + 1) → ℝ`. -/
theorem isNonResonantModZ_iff_linearIndependent_cons_one {k : ℕ} {θ : Fin k → ℝ} :
    IsNonResonantModZ θ ↔ LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) := by
  rw [isNonResonantModZ_iff_linearIndependent_option]
  have hcomp : Fin.cons (1 : ℝ) θ ∘ (finSuccEquiv k).symm = Option.elim' (1 : ℝ) θ := by
    ext x
    cases x <;> simp
  rw [← hcomp]
  exact linearIndependent_equiv (finSuccEquiv k).symm

/-- On `Fin k`, if `Fin.cons (1 : ℝ) θ` is `ℚ`-linearly independent, then `θ` is non-resonant
modulo `ℤ^k`. -/
theorem isNonResonantModZ_of_linearIndependent_cons_one {k : ℕ} {θ : Fin k → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) : IsNonResonantModZ θ :=
  isNonResonantModZ_iff_linearIndependent_cons_one.mpr hθ

end LinearIndependence

end UnitAddTorus
