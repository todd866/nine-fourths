import Unification.CenteredKernel
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Arithmetic shells of the centered torus Laplacian

The centered Fourier basis labels the spectrum by squared lengths of lattice
vectors. At odd grid size `2 * K + 1`, every representation of `n ≤ K²` lies
within the grid. The complex eigenspace then has one coordinate for each
ordered, signed representation of `n` as a sum of two squares.
-/

namespace Unification.TorusArithmeticShells

open Whole CenteredKernel Module

/-- Ordered pairs of Fourier indices with the given centered symbol. -/
abbrev ModeShell (N : ℕ) [NeZero N] (μ : ℂ) :=
  {i : Fin N × Fin N // centeredSymbol i.1 i.2 = μ}

/-- Ordered, signed representations of the integer shell. -/
abbrev LatticeShell (n : ℕ) := {v : ℤ × ℤ // v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)}

variable {N : ℕ} [NeZero N] {ζ : ℂ}

/-- An eigenvector or zero has Fourier support confined to the level set of the symbol. -/
theorem mem_eigenspace_iff_support (hz : IsPrimitiveRoot ζ N) (μ : ℂ) (W : Square N ℂ) :
    W ∈ Module.End.eigenspace (centeredLaplacian N ζ) μ ↔
      ∀ k d, centeredSymbol k d ≠ μ → centeredFourier hz W k d = 0 := by
  rw [Module.End.mem_eigenspace_iff, ← (centeredFourier hz).injective.eq_iff, map_smul]
  constructor
  · intro h k d hkd
    have e := congrArg (fun A : Square N ℂ => A k d) h
    change centeredFourier hz (centeredLaplacian N ζ W) k d = μ * centeredFourier hz W k d at e
    rw [centeredLaplacian_fourier hz] at e
    exact (mul_eq_zero.mp (show (centeredSymbol k d - μ) * centeredFourier hz W k d = 0 by
      rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hkd)
  · intro h
    ext k d
    rw [centeredLaplacian_fourier hz]
    change centeredSymbol k d * centeredFourier hz W k d = μ * centeredFourier hz W k d
    by_cases he : centeredSymbol k d = μ
    · rw [he]
    · rw [h k d he]; simp

/-- Restriction of the Fourier coefficients identifies the operator's eigenspace
with arbitrary complex amplitudes on its shell. -/
noncomputable def eigenspaceEquiv (hz : IsPrimitiveRoot ζ N) (μ : ℂ) :
    Module.End.eigenspace (centeredLaplacian N ζ) μ ≃ₗ[ℂ] (ModeShell N μ → ℂ) := by
  classical
  let expand (f : ModeShell N μ → ℂ) : Square N ℂ :=
    Matrix.of fun k d => if h : centeredSymbol k d = μ then f ⟨(k, d), h⟩ else 0
  exact
    { toFun := fun W i => centeredFourier hz W.val i.val.1 i.val.2
      invFun := fun f => ⟨(centeredFourier hz).symm (expand f), by
        rw [mem_eigenspace_iff_support hz, LinearEquiv.apply_symm_apply]
        intro k d h
        simp [expand, h]⟩
      left_inv := by
        intro W
        apply Subtype.ext
        apply (centeredFourier hz).injective
        rw [LinearEquiv.apply_symm_apply]
        ext k d
        by_cases h : centeredSymbol k d = μ
        · simp [expand, h]
        · simp [expand, h, (mem_eigenspace_iff_support hz μ _).mp W.property k d h]
      right_inv := by
        intro f
        funext i
        simp [expand, i.property]
      map_add' := by
        intro W V
        funext i
        simp
      map_smul' := by
        intro c W
        funext i
        simp }

/-- Geometric multiplicity counts the Fourier modes with this eigenvalue. -/
theorem eigenspace_finrank (hz : IsPrimitiveRoot ζ N) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (centeredLaplacian N ζ) μ) = Nat.card (ModeShell N μ) := by
  classical
  rw [(eigenspaceEquiv hz μ).finrank_eq, Nat.card_eq_fintype_card]
  simp

private def latticeIndex (K : ℕ) (i : Fin (2 * K + 1) × Fin (2 * K + 1)) : ℤ × ℤ :=
  ((i.1.val : ℤ) - K, (ZMod.finEquiv (2 * K + 1) i.2).valMinAbs)

private theorem symbol_eq_lattice (K : ℕ) (i : Fin (2 * K + 1) × Fin (2 * K + 1)) :
    centeredSymbol i.1 i.2 = (((latticeIndex K i).1 ^ 2 + (latticeIndex K i).2 ^ 2 : ℤ) : ℂ) := by
  have hk : (2 * K + 1) / 2 = K := by omega
  simp [centeredSymbol, latticeIndex, hk]

private theorem latticeIndex_injective (K : ℕ) : Function.Injective (latticeIndex K) := by
  intro i j h
  apply Prod.ext
  · apply Fin.ext
    have hx := congrArg Prod.fst h
    simp [latticeIndex] at hx
    exact hx
  · apply (ZMod.finEquiv _).injective
    apply ZMod.injective_valMinAbs
    exact congrArg Prod.snd h

/-- Below the squared cutoff, the finite shell contains every signed lattice
representative of the given radius. -/
noncomputable def inBandShellEquiv {K n : ℕ} (hn : n ≤ K ^ 2) :
    ModeShell (2 * K + 1) n ≃ LatticeShell n := by
  let f (i : ModeShell (2 * K + 1) n) : LatticeShell n :=
    ⟨latticeIndex K i.val, by
      have h := i.property
      rw [symbol_eq_lattice] at h
      exact_mod_cast h⟩
  refine Equiv.ofBijective f ⟨fun i j h => Subtype.ext <| latticeIndex_injective K
    (congrArg Subtype.val h), ?_⟩
  rintro ⟨⟨a, b⟩, hab⟩
  change a ^ 2 + b ^ 2 = (n : ℤ) at hab
  have hK : (n : ℤ) ≤ (K : ℤ)^2 := by exact_mod_cast hn
  have ha : |a| ≤ (K : ℤ) := by nlinarith [sq_abs a, sq_nonneg b, abs_nonneg a]
  have hb : |b| ≤ (K : ℤ) := by nlinarith [sq_abs b, sq_nonneg a, abs_nonneg b]
  obtain ⟨hal, har⟩ := abs_le.mp ha
  obtain ⟨hbl, hbr⟩ := abs_le.mp hb
  let k : Fin (2 * K + 1) := ⟨(a + K).toNat, by omega⟩
  let d := (ZMod.finEquiv (2 * K + 1)).symm (b : ZMod (2 * K + 1))
  have index : latticeIndex K (k, d) = (a, b) := by
    apply Prod.ext
    · change ((a + ↑K).toNat : ℤ) - K = a
      omega
    · change (ZMod.finEquiv _ d).valMinAbs = b
      rw [ZMod.valMinAbs_spec]
      refine ⟨(ZMod.finEquiv _).apply_symm_apply _, ?_⟩
      constructor <;> push_cast <;> omega
  have inShell : centeredSymbol k d = n := by
    rw [symbol_eq_lattice K (k, d), index]
    exact_mod_cast hab
  exact ⟨⟨(k, d), inShell⟩, Subtype.ext index⟩

/-- On the centered square torus the geometric multiplicity is exactly the
ordered, signed two-square representation number throughout the resolved band. -/
theorem inBand_finrank {K n : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2 * K + 1))
    (hn : n ≤ K ^ 2) :
    Module.finrank ℂ (Module.End.eigenspace (centeredLaplacian (2 * K + 1) ζ) (n : ℂ)) =
      Nat.card (LatticeShell n) :=
  (eigenspace_finrank hz n).trans (Nat.card_congr (inBandShellEquiv hn))

/-- In the resolved band an integer is an eigenvalue precisely when it is a sum
of two squares of natural numbers. -/
theorem hasEigenvalue_iff_sum_two_squares {K n : ℕ} {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ (2 * K + 1)) (hn : n ≤ K ^ 2) :
    Module.End.HasEigenvalue (centeredLaplacian (2 * K + 1) ζ) (n : ℂ) ↔
      ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  classical
  let e := inBandShellEquiv hn
  have hrep : Nonempty (LatticeShell n) ↔ ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
    constructor
    · rintro ⟨⟨⟨a, b⟩, h⟩⟩
      change a ^ 2 + b ^ 2 = ↑n at h
      refine ⟨a.natAbs, b.natAbs, ?_⟩
      exact_mod_cast (show (n : ℤ) = (a.natAbs : ℤ)^2 + (b.natAbs : ℤ)^2 by
        simpa only [Int.natCast_natAbs, sq_abs] using h.symm)
    · rintro ⟨a, b, h⟩
      exact ⟨⟨(a, b), by change (a : ℤ)^2 + (b : ℤ)^2 = n; exact_mod_cast h.symm⟩⟩
  rw [Module.End.hasEigenvalue_iff, ne_eq, ← Submodule.finrank_eq_zero, eigenspace_finrank hz,
    ← ne_eq, Nat.card_ne_zero, and_iff_left (by infer_instance : Finite (ModeShell (2 * K + 1) n))]
  exact e.nonempty_congr.trans hrep

/-- The resolved spectrum detects every prime congruent to three modulo four
that occurs to odd order in the proposed eigenvalue. -/
theorem hasEigenvalue_iff_prime_factors {K n : ℕ} {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ (2 * K + 1)) (hn : n ≤ K ^ 2) :
    Module.End.HasEigenvalue (centeredLaplacian (2 * K + 1) ζ) (n : ℂ) ↔
      ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) :=
  (hasEigenvalue_iff_sum_two_squares hz hn).trans Nat.eq_sq_add_sq_iff

/-- For a prime in the resolved band, the only excluded residue class is three
modulo four. This includes the ramified prime two. -/
theorem prime_hasEigenvalue_iff {K p : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2 * K + 1))
    (hp : p.Prime) (hband : p ≤ K ^ 2) :
    Module.End.HasEigenvalue (centeredLaplacian (2 * K + 1) ζ) (p : ℂ) ↔ p % 4 ≠ 3 := by
  rw [hasEigenvalue_iff_prime_factors hz hband]
  simp [hp.primeFactors, Nat.padicValNat_def, Nat.multiplicity_self hp.one_lt]

/-- Squared Fourier frequency with transverse weight `c`. Positive `c`
corresponds to rescaling the second side of a rectangular flat torus. -/
def rectangularSymbol (c a b : ℤ) : ℤ := a ^ 2 + c * b ^ 2

/-- Changing the transverse weight preserves every mode on the horizontal axis. -/
theorem rectangularSymbol_on_axis (c a : ℤ) : rectangularSymbol c a 0 = a ^ 2 := by
  simp [rectangularSymbol]

/-- The form `a² + 2b²` misses the entire residue class five modulo eight. -/
theorem rectangularSymbol_two_ne_five_mod_eight (a b : ℤ) :
    ¬ rectangularSymbol 2 a b ≡ 5 [ZMOD 8] := by
  have residues : ∀ x y : ZMod 8, x ^ 2 + 2 * y ^ 2 ≠ 5 := by decide
  intro h
  have he := (ZMod.intCast_eq_intCast_iff (rectangularSymbol 2 a b) 5 8).mpr h
  push_cast [rectangularSymbol] at he
  exact residues a b he

/-- In the common resolved band the square eigenvalues exclude three and include
five. The rectangular Fourier symbol with transverse weight two takes the
value three on `(1,1)` and never takes the value five. -/
theorem square_rectangular_prime_shells {K : ℕ} {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ (2 * K + 1)) (hband : 5 ≤ K ^ 2) :
    ¬ Module.End.HasEigenvalue (centeredLaplacian (2 * K + 1) ζ) (3 : ℂ) ∧
    Module.End.HasEigenvalue (centeredLaplacian (2 * K + 1) ζ) (5 : ℂ) ∧
    rectangularSymbol 2 1 1 = 3 ∧ ∀ a b : ℤ, rectangularSymbol 2 a b ≠ 5 := by
  have h3 := prime_hasEigenvalue_iff hz Nat.prime_three (show 3 ≤ K ^ 2 by omega)
  have h5 := prime_hasEigenvalue_iff hz (show Nat.Prime 5 by decide) hband
  refine ⟨fun h => h3.mp h rfl, h5.mpr (by decide), rfl, fun a b h => ?_⟩
  exact rectangularSymbol_two_ne_five_mod_eight a b (h ▸ Int.ModEq.refl _)

end Unification.TorusArithmeticShells

#print axioms Unification.TorusArithmeticShells.mem_eigenspace_iff_support
#print axioms Unification.TorusArithmeticShells.eigenspace_finrank
#print axioms Unification.TorusArithmeticShells.inBand_finrank
#print axioms Unification.TorusArithmeticShells.hasEigenvalue_iff_sum_two_squares
#print axioms Unification.TorusArithmeticShells.hasEigenvalue_iff_prime_factors
#print axioms Unification.TorusArithmeticShells.prime_hasEigenvalue_iff
#print axioms Unification.TorusArithmeticShells.rectangularSymbol_on_axis
#print axioms Unification.TorusArithmeticShells.rectangularSymbol_two_ne_five_mod_eight
#print axioms Unification.TorusArithmeticShells.square_rectangular_prime_shells
