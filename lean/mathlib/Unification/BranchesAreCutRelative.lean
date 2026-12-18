import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Unification.EntanglementSharedStructure
import Unification.MeasurementAsErasure
import Unification.Quantum.Entanglement
import Unification.StatAudit.Basic

/-!
# Branches are cut-relative

In finite-dimensional complex vector spaces, the branch count of a unit state vector
depends on the chosen orthonormal basis and is fixed only when a cut registers outcomes
into a record basis.

## Results

1. **Basis dependence.** For every `n ≥ 2`, there is a unit vector in `ℂ^n` with branch
   count `1` in the standard basis and branch count `n` in another orthonormal basis
   (explicitly a rotated basis at angle `π / 4` for `n = 2`, and the discrete Fourier
   basis for general `n ≥ 2`). Moreover, for every unit vector there is an orthonormal
   basis in which its branch count is `1`.
2. **Cut dependence of entanglement.** On `ℂ^4`, a single fixed unit vector is a product
   vector (Schmidt rank `1`) under the standard identification with `ℂ² ⊗ ℂ²` and
   maximally entangled (Schmidt rank `2`, not a product, reduced state `(1 / 2) • 1`
   proportional to the identity) under another identification that differs by an explicit
   unitary on `ℂ^4`.
3. **No basis-free branch structure.** Any function of a unit vector invariant under every
   unitary is constant on unit vectors. Consequently neither the branch count nor the
   multiset of branch weights is unitary-invariant or a function of the state alone.
4. **Registration fixes the branches.** Coupling the system in a measured orthonormal basis
   to a record system and tracing out the unread part (via the unitary dilation and partial
   trace in `Unification.MeasurementAsErasure`) yields a reduced state that is diagonal in
   the record basis, with nonzero diagonal entry count equal to the branch count of the
   original vector in the measured basis.
5. **Statistical blind spot.** Expressed as a `StatAudit.BlindSpot`, the statistic mapping
   a unit state (or state-and-basis pair) to its state vector up to unitary change of basis
   cannot decide the property of having at least two branches.

**THESIS.** A branch is what a chosen cut records; counting branches counts records of that
cut, and no count belongs to the state itself.
-/

namespace Unification.BranchesAreCutRelative

open Matrix Finset
open scoped BigOperators Kronecker TensorProduct

noncomputable section

/-! ## Core definitions: unit states, orthonormal bases, and branch counts -/

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unit state vector in `ℂ^ι`, normalized by `star vec ⬝ᵥ vec = 1`. -/
@[ext]
structure UnitState (ι : Type*) [Fintype ι] where
  /-- Underlying complex state vector. -/
  vec : ι → ℂ
  /-- Unit normalization `⟨vec, vec⟩ = 1`. -/
  norm_eq_one : star vec ⬝ᵥ vec = 1

omit [DecidableEq ι] in
/-- Every unit state vector is nonzero. -/
theorem UnitState.ne_zero (s : UnitState ι) : s.vec ≠ 0 := by
  intro h0
  have h := s.norm_eq_one
  rw [h0] at h
  simp at h

omit [DecidableEq ι] in
/-- Existence of a unit state in `ℂ^ι` forces `ι` to be nonempty. -/
theorem UnitState.nonempty (s : UnitState ι) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 := s.norm_eq_one
  simp [dotProduct] at h0

/-- The identity matrix is unitary. -/
theorem isUnitary_one : EntanglementSharedStructure.IsUnitary (1 : Matrix ι ι ℂ) := by
  constructor <;> simp

/-- The conjugate transpose of a unitary matrix is unitary. -/
theorem isUnitary_conjTranspose {U : Matrix ι ι ℂ}
    (hU : EntanglementSharedStructure.IsUnitary U) :
    EntanglementSharedStructure.IsUnitary Uᴴ := by
  exact ⟨by simpa using hU.2, by simpa using hU.1⟩

/-- The product of two unitary matrices is unitary. -/
theorem isUnitary_mul {U V : Matrix ι ι ℂ}
    (hU : EntanglementSharedStructure.IsUnitary U)
    (hV : EntanglementSharedStructure.IsUnitary V) :
    EntanglementSharedStructure.IsUnitary (U * V) := by
  constructor
  · calc (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hV.1]
      _ = 1 := by rw [Matrix.mul_one, hU.1]
  · calc (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * 1 * V := by rw [hU.2]
      _ = 1 := by rw [Matrix.mul_one, hV.2]

/-- Action of a unitary matrix on a unit state. -/
def UnitState.actUnitary (U : Matrix ι ι ℂ)
    (hU : EntanglementSharedStructure.IsUnitary U) (s : UnitState ι) : UnitState ι where
  vec := U *ᵥ s.vec
  norm_eq_one := by
    rw [EntanglementSharedStructure.unitary_preserves_dotProduct hU, s.norm_eq_one]

/-- Standard basis unit state `|i⟩ = Pi.single i 1`. -/
def stdUnitState (i : ι) : UnitState ι where
  vec := Pi.single i (1 : ℂ)
  norm_eq_one := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

/-- An orthonormal basis of `ℂ^ι` indexed by `ι`. -/
@[ext]
structure ONBasis (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Basis vectors `e_i : ι → ℂ`. -/
  vec : ι → (ι → ℂ)
  /-- Orthonormality `⟨e_i, e_j⟩ = δ_{ij}`. -/
  orthonormal : ∀ i j : ι, star (vec i) ⬝ᵥ vec j = if i = j then 1 else 0

namespace ONBasis

/-- The unitary matrix whose `j`-th column is the `j`-th basis vector `B.vec j`. -/
def unitary (B : ONBasis ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => B.vec j i

/-- The column matrix of an orthonormal basis is unitary. -/
theorem unitary_isUnitary (B : ONBasis ι) :
    EntanglementSharedStructure.IsUnitary B.unitary := by
  have hleft : B.unitaryᴴ * B.unitary = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitary, Matrix.of_apply,
      Matrix.one_apply]
    simpa [dotProduct, Pi.star_apply] using B.orthonormal j k
  exact ⟨mul_eq_one_comm.mp hleft, hleft⟩

/-- Construct an orthonormal basis from the columns of a unitary matrix. -/
def ofUnitary (U : Matrix ι ι ℂ) (hU : EntanglementSharedStructure.IsUnitary U) : ONBasis ι where
  vec j i := U i j
  orthonormal j k := by
    have h := congrFun (congrFun hU.2 j) k
    simpa [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] using h

@[simp]
theorem ofUnitary_unitary (U : Matrix ι ι ℂ) (hU : EntanglementSharedStructure.IsUnitary U) :
    (ofUnitary U hU).unitary = U := by
  ext i j
  rfl

/-- Expansion coefficient `⟨B.vec i, ψ⟩` of `ψ` along the `i`-th basis vector. -/
def coeff (B : ONBasis ι) (ψ : ι → ℂ) (i : ι) : ℂ :=
  star (B.vec i) ⬝ᵥ ψ

/-- Coefficients in `B` are given by `B.unitaryᴴ *ᵥ ψ`. -/
theorem coeff_eq_conjTranspose_mulVec (B : ONBasis ι) (ψ : ι → ℂ) :
    B.coeff ψ = B.unitaryᴴ *ᵥ ψ := by
  ext i
  simp [coeff, unitary, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply]

/-- Completeness: every vector equals the sum of its `B`-coefficients times the basis vectors. -/
theorem sum_coeff_smul (B : ONBasis ι) (ψ : ι → ℂ) :
    ∑ i : ι, B.coeff ψ i • B.vec i = ψ := by
  have hmul : B.unitary *ᵥ (B.coeff ψ) = ψ := by
    rw [coeff_eq_conjTranspose_mulVec, Matrix.mulVec_mulVec, B.unitary_isUnitary.1,
      Matrix.one_mulVec]
  ext k
  have hk := congrFun hmul k
  simpa [Matrix.mulVec, dotProduct, unitary, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm] using hk

/-- Changing to an orthonormal basis preserves the squared norm. -/
theorem coeff_dotProduct (B : ONBasis ι) (ψ : ι → ℂ) :
    star (B.coeff ψ) ⬝ᵥ B.coeff ψ = star ψ ⬝ᵥ ψ := by
  rw [coeff_eq_conjTranspose_mulVec]
  exact EntanglementSharedStructure.unitary_preserves_dotProduct
    (isUnitary_conjTranspose B.unitary_isUnitary) ψ

/-- The standard orthonormal basis of `ℂ^ι`. -/
def std (ι : Type*) [Fintype ι] [DecidableEq ι] : ONBasis ι where
  vec i := Pi.single i (1 : ℂ)
  orthonormal i j := by
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte]
      rw [dotProduct, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · simp only [h, ↓reduceIte]
      rw [dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki
        simp [h]
      · simp [hki]

@[simp]
theorem coeff_std (ψ : ι → ℂ) (i : ι) : (std ι).coeff ψ i = ψ i := by
  simp [coeff, std, dotProduct, Pi.single_apply]

@[simp]
theorem coeff_self (B : ONBasis ι) (j : ι) : B.coeff (B.vec j) = Pi.single j (1 : ℂ) := by
  ext i
  rw [coeff, B.orthonormal i j, Pi.single_apply]

/-- Each basis vector of an orthonormal basis is a unit state. -/
def unitState (B : ONBasis ι) (i : ι) : UnitState ι where
  vec := B.vec i
  norm_eq_one := by
    simpa using B.orthonormal i i

end ONBasis

/-- The **branch count** of a vector `ψ` relative to an orthonormal basis `B`: the number
of basis elements on which `ψ` has a nonzero coefficient. -/
def branchCount (B : ONBasis ι) (ψ : ι → ℂ) : ℕ :=
  (Finset.univ.filter fun i : ι => B.coeff ψ i ≠ 0).card

/-- The multiset of squared magnitudes `‖⟨e_i, ψ⟩‖²` across all basis elements of `B`. -/
def branchWeights (B : ONBasis ι) (ψ : ι → ℂ) : Multiset ℝ :=
  Finset.univ.val.map fun i : ι => ‖B.coeff ψ i‖ ^ 2

/-- The multiset of nonzero squared magnitudes `‖⟨e_i, ψ⟩‖²` across basis elements of `B`. -/
def nonzeroBranchWeights (B : ONBasis ι) (ψ : ι → ℂ) : Multiset ℝ :=
  (Finset.univ.filter fun i : ι => B.coeff ψ i ≠ 0).val.map fun i : ι => ‖B.coeff ψ i‖ ^ 2

/-- Every unit vector has branch count at least `1` in any orthonormal basis. -/
theorem one_le_branchCount (B : ONBasis ι) (s : UnitState ι) : 1 ≤ branchCount B s.vec := by
  by_contra hlt
  have h0 : branchCount B s.vec = 0 := by omega
  have hall : ∀ i : ι, B.coeff s.vec i = 0 := by
    intro i
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j : ι => B.coeff s.vec j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hpos : 0 < branchCount B s.vec := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have hnorm := B.coeff_dotProduct s.vec
  rw [s.norm_eq_one] at hnorm
  have hzero : star (B.coeff s.vec) ⬝ᵥ B.coeff s.vec = 0 := by
    simp [dotProduct, hall]
  rw [hzero] at hnorm
  exact zero_ne_one hnorm

/-- The branch count is bounded above by the dimension `|ι|`. -/
theorem branchCount_le_card (B : ONBasis ι) (ψ : ι → ℂ) :
    branchCount B ψ ≤ Fintype.card ι := by
  simpa [branchCount] using
    Finset.card_filter_le (Finset.univ : Finset ι) (fun i => B.coeff ψ i ≠ 0)

/-- Any basis vector of `B` has branch count `1` in `B`. -/
theorem branchCount_basis_vec (B : ONBasis ι) (j : ι) : branchCount B (B.vec j) = 1 := by
  unfold branchCount
  have hfilt : Finset.univ.filter (fun i : ι => B.coeff (B.vec j) i ≠ 0) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ONBasis.coeff_self, Pi.single_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [hfilt, Finset.card_singleton]

/-- A standard basis vector has branch count `1` in the standard basis. -/
theorem branchCount_std_single (j : ι) :
    branchCount (ONBasis.std ι) (Pi.single j (1 : ℂ)) = 1 :=
  branchCount_basis_vec (ONBasis.std ι) j

/-- Rewriting `branchCount` via `B.unitaryᴴ *ᵥ ψ` in the standard basis. -/
theorem branchCount_eq_std_conjTranspose_mulVec (B : ONBasis ι) (ψ : ι → ℂ) :
    branchCount B ψ = branchCount (ONBasis.std ι) (B.unitaryᴴ *ᵥ ψ) := by
  unfold branchCount
  congr 1
  ext i
  simp [B.coeff_eq_conjTranspose_mulVec]

end Core

/-! ## Section 1: Basis dependence -/

section BasisDependence

/-- Explicit rotated orthonormal basis of `ℂ²` at real angle `θ`. -/
def rotatedBasis (θ : ℝ) : ONBasis (Fin 2) where
  vec
    | 0 => ![(Real.cos θ : ℂ), (Real.sin θ : ℂ)]
    | 1 => ![(-(Real.sin θ) : ℂ), (Real.cos θ : ℂ)]
  orthonormal i j := by
    have hcs : ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) = 1 := by
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      exact_mod_cast (by linarith [sq (Real.cos θ), sq (Real.sin θ)] :
        Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, dotProduct, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_neg,
        Complex.conj_ofReal, ↓reduceIte, h01, h10]
    · exact hcs
    · ring
    · ring
    · calc
        (-(Real.sin θ : ℂ)) * (-(Real.sin θ : ℂ)) + (Real.cos θ : ℂ) * (Real.cos θ : ℂ)
            = (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
              ring
        _ = 1 := hcs

/-- **Item 1 (`n = 2`, explicit rotated basis):** `e₀ = (1, 0)` has branch count `1` in the
standard basis of `ℂ²` and branch count `2` in the `π / 4`-rotated basis. -/
theorem basis_dependence_two :
    let s := stdUnitState (0 : Fin 2)
    branchCount (ONBasis.std (Fin 2)) s.vec = 1 ∧
    branchCount (rotatedBasis (Real.pi / 4)) s.vec = 2 := by
  dsimp only
  refine ⟨branchCount_std_single (0 : Fin 2), ?_⟩
  unfold branchCount
  have h0 : (rotatedBasis (Real.pi / 4)).coeff (stdUnitState (0 : Fin 2)).vec 0 =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    simp [ONBasis.coeff, rotatedBasis, stdUnitState, dotProduct, Fin.sum_univ_two,
      Real.cos_pi_div_four, map_ofNat]
  have h1 : (rotatedBasis (Real.pi / 4)).coeff (stdUnitState (0 : Fin 2)).vec 1 =
      ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) := by
    simp [ONBasis.coeff, rotatedBasis, stdUnitState, dotProduct, Fin.sum_univ_two,
      Real.sin_pi_div_four, map_ofNat]
  have hfilt :
      Finset.univ.filter (fun i : Fin 2 =>
        (rotatedBasis (Real.pi / 4)).coeff (stdUnitState (0 : Fin 2)).vec i ≠ 0) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases i
    · change (rotatedBasis (Real.pi / 4)).coeff (stdUnitState (0 : Fin 2)).vec 0 ≠ 0
      rw [h0, Complex.ofReal_ne_zero]
      positivity
    · change (rotatedBasis (Real.pi / 4)).coeff (stdUnitState (0 : Fin 2)).vec 1 ≠ 0
      rw [h1, Complex.ofReal_ne_zero]
      have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
      linarith
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- The `j`-th vector of the discrete Fourier basis on `ℂ^n`. -/
def dftVec (n : ℕ) (j : Fin n) : Fin n → ℂ :=
  fun k => ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (n : ℂ))

/-- The discrete Fourier orthonormal basis on `ℂ^n` (`n > 0`). -/
def dftBasis (n : ℕ) (hn : 0 < n) : ONBasis (Fin n) where
  vec := dftVec n
  orthonormal j m := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hsqrt_sq : ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) =
        ((1 / (n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [one_div_mul_one_div, Real.mul_self_sqrt hnR.le]
    let d : ℤ := (m.val : ℤ) - (j.val : ℤ)
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ))
    have hterm : ∀ k : Fin n,
        star (dftVec n j k) * dftVec n m k = ((1 / (n : ℝ) : ℝ) : ℂ) * ζ ^ k.val := by
      intro k
      simp only [dftVec, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj :
          (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (n : ℂ)) =
            -(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (n : ℂ)) := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj]
      calc
        ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (n : ℂ))) *
            (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (n : ℂ)))
            = (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (n : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (n : ℂ))) := by
              ring
        _ = ((1 / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (n : ℂ)) +
                2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (n : ℂ)) := by
              rw [hsqrt_sq, ← Complex.exp_add]
        _ = ((1 / (n : ℝ) : ℝ) : ℂ) * ζ ^ k.val := by
              congr 1
              rw [← Complex.exp_nat_mul]
              congr 1
              simp only [d, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]
              ring
    have hdot : star (dftVec n j) ⬝ᵥ dftVec n m =
        ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.range n, ζ ^ k := by
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    rw [hdot]
    by_cases hjm : j = m
    · subst hjm
      have hζ : ζ = 1 := by simp [ζ, d]
      simp only [↓reduceIte, hζ, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      push_cast
      field_simp [hnC]
    · simp only [hjm, ↓reduceIte]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨r, hr⟩ := h1
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
          exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hmul : 2 * Real.pi * Complex.I * (d : ℂ) =
            (r : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by
          have := congrArg (· * (n : ℂ)) hr
          simpa [div_mul_cancel₀ _ hnC] using this
        have hmul' : (2 * Real.pi * Complex.I) * (d : ℂ) =
            (2 * Real.pi * Complex.I) * ((r : ℂ) * (n : ℂ)) := by
          linear_combination hmul
        have hdC : (d : ℂ) = ((r * (n : ℤ) : ℤ) : ℂ) := by
          have := mul_left_cancel₀ h2piI hmul'
          simpa [Int.cast_mul, Int.cast_natCast] using this
        have hdZ : d = r * (n : ℤ) := Int.cast_injective hdC
        have hd_lt : d < (n : ℤ) := by
          dsimp [d]
          omega
        have hd_gt : -(n : ℤ) < d := by
          dsimp [d]
          omega
        have hr0 : r = 0 := by
          by_contra hrne
          rcases lt_or_gt_of_ne hrne with hrlt | hrgt
          · have : r ≤ -1 := by omega
            have : r * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
            omega
          · have : 1 ≤ r := by omega
            have : (n : ℤ) ≤ r * (n : ℤ) := by nlinarith
            omega
        have hd0 : d = 0 := by simp [hdZ, hr0]
        apply hjm
        apply Fin.ext
        dsimp [d] at hd0
        omega
      have hζ_pow : ζ ^ n = 1 := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        have hexp : (n : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ)) =
            (d : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hnC]
        rw [hexp]
        exact Complex.exp_int_mul_two_pi_mul_I d
      have hsum0 : ∑ k ∈ Finset.range n, ζ ^ k = 0 := by
        have hgeom := geom_sum_mul ζ n
        rw [hζ_pow, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
      rw [hsum0, mul_zero]

/-- Every discrete Fourier coefficient of `e₀` equals `1 / √n`. -/
theorem dftBasis_coeff_zero (n : ℕ) (hn : 0 < n) (j : Fin n) :
    (dftBasis n hn).coeff (stdUnitState (⟨0, hn⟩ : Fin n)).vec j =
      ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
  rw [ONBasis.coeff, dotProduct, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [dftBasis, dftVec, stdUnitState]
  · intro k _ hk
    simp [stdUnitState, hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `e₀` has branch count `n` in the discrete Fourier basis on `ℂ^n`. -/
theorem branchCount_dftBasis_zero (n : ℕ) (hn : 0 < n) :
    branchCount (dftBasis n hn) (stdUnitState (⟨0, hn⟩ : Fin n)).vec = n := by
  unfold branchCount
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfilt :
      Finset.univ.filter (fun j : Fin n =>
        (dftBasis n hn).coeff (stdUnitState (⟨0, hn⟩ : Fin n)).vec j ≠ 0) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, dftBasis_coeff_zero]
    rw [Complex.ofReal_ne_zero]
    positivity
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- **Item 1 (general `n ≥ 2`):** there is a unit vector with branch count `1` in the
standard basis and branch count `n` in the discrete Fourier orthonormal basis. -/
theorem basis_dependence_general {n : ℕ} (hn : 2 ≤ n) :
    ∃ (s : UnitState (Fin n)) (B : ONBasis (Fin n)),
      branchCount (ONBasis.std (Fin n)) s.vec = 1 ∧
      branchCount B s.vec = n := by
  have hn0 : 0 < n := by omega
  exact ⟨stdUnitState (⟨0, hn0⟩ : Fin n), dftBasis n hn0,
    branchCount_std_single (⟨0, hn0⟩ : Fin n), branchCount_dftBasis_zero n hn0⟩

/-- **Item 1 (single-branch basis for every unit vector):** for every unit state vector
`s` in `ℂ^ι`, there exists an orthonormal basis in which its branch count is `1`. -/
theorem exists_basis_branchCount_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : UnitState ι) :
    ∃ B : ONBasis ι, branchCount B s.vec = 1 := by
  obtain ⟨i₀⟩ := s.nonempty
  let e₀ := stdUnitState i₀
  obtain ⟨V, hV, hVe⟩ := EntanglementSharedStructure.exists_unitary_mulVec_eq
    e₀.norm_eq_one s.norm_eq_one
  let B := ONBasis.ofUnitary V hV
  refine ⟨B, ?_⟩
  have hvec : B.vec i₀ = s.vec := by
    ext k
    have hk := congrFun hVe k
    simpa [B, ONBasis.ofUnitary, e₀, stdUnitState, Matrix.mulVec, dotProduct,
      Pi.single_apply] using hk
  rw [← hvec]
  exact branchCount_basis_vec B i₀

end BasisDependence

/-! ## Section 2: Cut dependence of entanglement -/

section CutDependence

/-- Explicit unitary matrix on `ℂ⁴` mapping the first standard basis vector `|00⟩` to
the maximally entangled state `(|00⟩ + |11⟩) / √2`. -/
def bellUnitary : Matrix (Fin 4) (Fin 4) ℂ :=
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  !![c, 0, c, 0;
     0, c, 0, c;
     0, c, 0, -c;
     c, 0, -c, 0]

/-- `bellUnitary` is unitary on `ℂ⁴`. -/
theorem bellUnitary_isUnitary : EntanglementSharedStructure.IsUnitary bellUnitary := by
  have hinv_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      positivity
    have hmul : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, h2]
    rw [hmul]
    norm_num
  have hleft : bellUnitaryᴴ * bellUnitary = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bellUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        hinv_sq]
  exact ⟨mul_eq_one_comm.mp hleft, hleft⟩

/-- A unitary matrix `U` on `ℂ⁴` induces a linear equivalence `ℂ⁴ ≃ₗ[ℂ] ℂ² ⊗ ℂ²`
whose coefficient matrix on `ψ` is `EntanglementSharedStructure.bipartiteCoeff 2 2 U ψ`. -/
def bipartiteIdentification (U : Matrix (Fin 4) (Fin 4) ℂ)
    (hU : EntanglementSharedStructure.IsUnitary U) :
    (Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) where
  toFun ψ := Quantum.coefficients.symm (EntanglementSharedStructure.bipartiteCoeff 2 2 U ψ)
  invFun Φ := Uᴴ *ᵥ (fun k : Fin 4 =>
    let p := (finProdFinEquiv (m := 2) (n := 2)).symm k
    Quantum.coefficients Φ p.1 p.2)
  map_add' ψ₁ ψ₂ := by
    rw [← map_add]
    congr 1
    ext i j
    simp [EntanglementSharedStructure.bipartiteCoeff, Matrix.mulVec_add]
  map_smul' c ψ := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    ext i j
    simp [EntanglementSharedStructure.bipartiteCoeff, Matrix.mulVec_smul]
  left_inv ψ := by
    have hsimp :
        (fun k : Fin 4 =>
          let p := (finProdFinEquiv (m := 2) (n := 2)).symm k
          Quantum.coefficients
            (Quantum.coefficients.symm (EntanglementSharedStructure.bipartiteCoeff 2 2 U ψ))
            p.1 p.2) = U *ᵥ ψ := by
      ext k
      dsimp only
      rw [LinearEquiv.apply_symm_apply]
      simp [EntanglementSharedStructure.bipartiteCoeff]
    dsimp only
    rw [hsimp, Matrix.mulVec_mulVec, hU.2, Matrix.one_mulVec]
  right_inv Φ := by
    apply Quantum.coefficients.injective
    rw [LinearEquiv.apply_symm_apply]
    ext i j
    simp only [EntanglementSharedStructure.bipartiteCoeff, Matrix.of_apply, Matrix.mulVec_mulVec,
      hU.1, Matrix.one_mulVec, Equiv.symm_apply_apply]

@[simp]
theorem coefficients_bipartiteIdentification (U : Matrix (Fin 4) (Fin 4) ℂ)
    (hU : EntanglementSharedStructure.IsUnitary U) (ψ : Fin 4 → ℂ) :
    Quantum.coefficients (bipartiteIdentification U hU ψ) =
      EntanglementSharedStructure.bipartiteCoeff 2 2 U ψ := by
  simp [bipartiteIdentification]

/-- The two identifications differ by the unitary `U` on `ℂ⁴`. -/
theorem bipartiteIdentification_eq_comp_unitary (U : Matrix (Fin 4) (Fin 4) ℂ)
    (hU : EntanglementSharedStructure.IsUnitary U) (ψ : Fin 4 → ℂ) :
    bipartiteIdentification U hU ψ =
      bipartiteIdentification 1 isUnitary_one (U *ᵥ ψ) := by
  apply Quantum.coefficients.injective
  simp [EntanglementSharedStructure.bipartiteCoeff]

/-- Coefficient matrix of `e₀` under `bellUnitary` equals `maxEntangledMat 2 2 2`. -/
theorem bipartiteCoeff_bellUnitary_zero :
    EntanglementSharedStructure.bipartiteCoeff 2 2 bellUnitary (stdUnitState (0 : Fin 4)).vec =
      EntanglementSharedStructure.maxEntangledMat 2 2 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EntanglementSharedStructure.bipartiteCoeff, EntanglementSharedStructure.maxEntangledMat,
      bellUnitary, stdUnitState, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      finProdFinEquiv]

/-- Coefficient matrix of `e₀` under the identity identification is the product matrix
`|0⟩⟨0| = vecMulVec e₀ e₀`. -/
theorem bipartiteCoeff_one_zero :
    EntanglementSharedStructure.bipartiteCoeff 2 2 1 (stdUnitState (0 : Fin 4)).vec =
      Matrix.vecMulVec (Pi.single (0 : Fin 2) 1) (Pi.single (0 : Fin 2) 1) := by
  ext i j
  simp only [EntanglementSharedStructure.bipartiteCoeff, Matrix.of_apply, Matrix.one_mulVec,
    stdUnitState, Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [finProdFinEquiv, Fin.ext_iff]

/-- **Item 2 (Cut dependence of entanglement on `ℂ⁴`):**
The single fixed unit vector `ψ₀ = stdUnitState 0` on `ℂ⁴` is:
- a product state (Schmidt rank `1`) under the standard identification `ℂ⁴ ≃ ℂ² ⊗ ℂ²`, and
- maximally entangled (not a product state, Schmidt rank `2`, reduced density matrix equal
  to `(1 / 2) • 1` proportional to the identity) under the identification differing by the
  explicit unitary `bellUnitary` on `ℂ⁴`. -/
theorem entanglement_cut_dependence_four_dim :
    let ψ₀ := (stdUnitState (0 : Fin 4)).vec
    let id₁ := bipartiteIdentification 1 isUnitary_one
    let id₂ := bipartiteIdentification bellUnitary bellUnitary_isUnitary
    (∀ ψ, id₂ ψ = id₁ (bellUnitary *ᵥ ψ)) ∧
    (Quantum.IsProduct (id₁ ψ₀) ∧ Quantum.schmidtRank (id₁ ψ₀) = 1) ∧
    (¬ Quantum.IsProduct (id₂ ψ₀) ∧ Quantum.schmidtRank (id₂ ψ₀) = 2 ∧
      Quantum.reducedLeft (id₂ ψ₀) = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  dsimp only
  refine ⟨fun ψ => bipartiteIdentification_eq_comp_unitary bellUnitary bellUnitary_isUnitary ψ,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [Quantum.isProduct_iff_isProductMatrix, coefficients_bipartiteIdentification]
    exact ⟨Pi.single (0 : Fin 2) 1, Pi.single (0 : Fin 2) 1, bipartiteCoeff_one_zero⟩
  · unfold Quantum.schmidtRank
    rw [coefficients_bipartiteIdentification]
    have hM : EntanglementSharedStructure.IsPureState
        (EntanglementSharedStructure.bipartiteCoeff 2 2 1 (stdUnitState (0 : Fin 4)).vec) :=
      EntanglementSharedStructure.bipartiteCoeff_isPureState 2 2 isUnitary_one
        (stdUnitState (0 : Fin 4)).norm_eq_one
    have hprod : EntanglementSharedStructure.IsProductState
        (EntanglementSharedStructure.bipartiteCoeff 2 2 1 (stdUnitState (0 : Fin 4)).vec) :=
      ⟨Pi.single (0 : Fin 2) 1, Pi.single (0 : Fin 2) 1, bipartiteCoeff_one_zero⟩
    exact (EntanglementSharedStructure.isProductState_iff_sharedDim_eq_one hM).mp hprod
  · rw [Quantum.isProduct_iff_isProductMatrix, coefficients_bipartiteIdentification,
      bipartiteCoeff_bellUnitary_zero]
    have hM := EntanglementSharedStructure.maxEntangledMat_isPureState (a := 2) (b := 2) (r := 2)
      (by omega) le_rfl le_rfl
    have hsr := (EntanglementSharedStructure.maxEntangledMat_sharedDim_and_entropy
      (a := 2) (b := 2) (r := 2) (by omega) le_rfl le_rfl).1
    intro hprod
    have h1 := (EntanglementSharedStructure.isProductState_iff_sharedDim_eq_one hM).mp hprod
    omega
  · unfold Quantum.schmidtRank
    rw [coefficients_bipartiteIdentification, bipartiteCoeff_bellUnitary_zero]
    exact (EntanglementSharedStructure.maxEntangledMat_sharedDim_and_entropy
      (a := 2) (b := 2) (r := 2) (by omega) le_rfl le_rfl).1
  · unfold Quantum.reducedLeft
    rw [coefficients_bipartiteIdentification, bipartiteCoeff_bellUnitary_zero]
    rw [EntanglementSharedStructure.maxEntangledMat_reducedLeft_mat (a := 2) (b := 2) (r := 2)
      (by omega) le_rfl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end CutDependence

/-! ## Section 3: No basis-free branch structure -/

section NoBasisFreeStructure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Item 3 (Unitary invariance forces constancy):** any function on unit states that is
invariant under every unitary matrix is constant on unit states. -/
theorem unitary_invariant_const {α : Type*} (f : UnitState ι → α)
    (hinv : ∀ (U : Matrix ι ι ℂ) (hU : EntanglementSharedStructure.IsUnitary U)
      (s : UnitState ι), f (s.actUnitary U hU) = f s)
    (s₁ s₂ : UnitState ι) : f s₁ = f s₂ := by
  obtain ⟨U, hU, hUs⟩ := EntanglementSharedStructure.exists_unitary_mulVec_eq
    s₁.norm_eq_one s₂.norm_eq_one
  have heq : s₁.actUnitary U hU = s₂ := UnitState.ext hUs
  rw [← heq, hinv U hU s₁]

/-- Raw-vector form of unitary invariance forcing constancy on all unit vectors. -/
theorem unitary_invariant_vec_const {α : Type*} (f : (ι → ℂ) → α)
    (hinv : ∀ (U : Matrix ι ι ℂ), EntanglementSharedStructure.IsUnitary U →
      ∀ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 → f (U *ᵥ ψ) = f ψ)
    {ψ₁ ψ₂ : ι → ℂ} (h₁ : star ψ₁ ⬝ᵥ ψ₁ = 1) (h₂ : star ψ₂ ⬝ᵥ ψ₂ = 1) :
    f ψ₁ = f ψ₂ := by
  obtain ⟨U, hU, hUψ⟩ := EntanglementSharedStructure.exists_unitary_mulVec_eq h₁ h₂
  rw [← hUψ, hinv U hU ψ₁ h₁]

/-- Uniform superposition of all basis vectors of `B` on `ℂ^n` (`n > 0`). -/
def uniformInBasis {n : ℕ} (hn : 0 < n) (B : ONBasis (Fin n)) : UnitState (Fin n) where
  vec := B.unitary *ᵥ (dftBasis n hn).unitaryᴴ *ᵥ (stdUnitState (⟨0, hn⟩ : Fin n)).vec
  norm_eq_one := by
    have hU := isUnitary_mul B.unitary_isUnitary
      (isUnitary_conjTranspose (dftBasis n hn).unitary_isUnitary)
    have hmul : B.unitary *ᵥ (dftBasis n hn).unitaryᴴ *ᵥ (stdUnitState (⟨0, hn⟩ : Fin n)).vec =
        (B.unitary * (dftBasis n hn).unitaryᴴ) *ᵥ (stdUnitState (⟨0, hn⟩ : Fin n)).vec := by
      rw [Matrix.mulVec_mulVec]
    rw [hmul, EntanglementSharedStructure.unitary_preserves_dotProduct hU]
    exact (stdUnitState (⟨0, hn⟩ : Fin n)).norm_eq_one

/-- Every `B`-coefficient of `uniformInBasis hn B` equals `1 / √n`. -/
theorem coeff_uniformInBasis {n : ℕ} (hn : 0 < n) (B : ONBasis (Fin n)) (j : Fin n) :
    B.coeff (uniformInBasis hn B).vec j = ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
  have h1 : B.coeff (uniformInBasis hn B).vec =
      (dftBasis n hn).coeff (stdUnitState (⟨0, hn⟩ : Fin n)).vec := by
    rw [B.coeff_eq_conjTranspose_mulVec, (dftBasis n hn).coeff_eq_conjTranspose_mulVec]
    dsimp [uniformInBasis]
    rw [Matrix.mulVec_mulVec, B.unitary_isUnitary.2, Matrix.one_mulVec]
  rw [h1]
  exact dftBasis_coeff_zero n hn j

/-- `uniformInBasis hn B` has branch count `n` in `B`. -/
theorem branchCount_uniformInBasis {n : ℕ} (hn : 0 < n) (B : ONBasis (Fin n)) :
    branchCount B (uniformInBasis hn B).vec = n := by
  unfold branchCount
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfilt :
      Finset.univ.filter (fun j : Fin n => B.coeff (uniformInBasis hn B).vec j ≠ 0) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, coeff_uniformInBasis]
    rw [Complex.ofReal_ne_zero]
    positivity
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- For `n ≥ 1`, `1` belongs to `branchWeights B (B.vec 0)` and `nonzeroBranchWeights B (B.vec 0)`. -/
private theorem one_mem_branchWeights_basis_vec {n : ℕ} (hn : 0 < n) (B : ONBasis (Fin n)) :
    (1 : ℝ) ∈ branchWeights B (B.vec ⟨0, hn⟩) ∧
    (1 : ℝ) ∈ nonzeroBranchWeights B (B.vec ⟨0, hn⟩) := by
  have hc : B.coeff (B.vec ⟨0, hn⟩) ⟨0, hn⟩ = 1 := by simp
  constructor
  · exact Multiset.mem_map.mpr ⟨⟨0, hn⟩, Finset.mem_val.mpr (Finset.mem_univ _), by simp [hc]⟩
  · refine Multiset.mem_map.mpr ⟨⟨0, hn⟩, ?_, by simp [hc]⟩
    exact Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hc]; exact one_ne_zero⟩)

private theorem one_not_mem_branchWeights_uniform {n : ℕ} (hn : 2 ≤ n) (B : ONBasis (Fin n)) :
    (1 : ℝ) ∉ branchWeights B (uniformInBasis (by omega) B).vec ∧
    (1 : ℝ) ∉ nonzeroBranchWeights B (uniformInBasis (by omega) B).vec := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hval : ∀ j : Fin n, ‖B.coeff (uniformInBasis hn0 B).vec j‖ ^ 2 = 1 / (n : ℝ) := by
    intro j
    rw [coeff_uniformInBasis, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_pow, one_pow, Real.sq_sqrt hnR.le]
  have hne : (1 / (n : ℝ)) ≠ 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    intro h
    field_simp [hnR.ne'] at h
    linarith
  constructor
  · intro hmem
    rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
    rw [hval j] at hj
    exact hne hj
  · intro hmem
    rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
    rw [hval j] at hj
    exact hne hj

/-- **Item 3 (Consequence for branch count, unitary invariance):** for `n ≥ 2` and any
orthonormal basis `B`, `branchCount B` is not invariant under unitaries. -/
theorem branchCount_not_unitary_invariant {n : ℕ} (hn : 2 ≤ n) (B : ONBasis (Fin n)) :
    ¬ ∀ (U : Matrix (Fin n) (Fin n) ℂ), EntanglementSharedStructure.IsUnitary U →
      ∀ (s : UnitState (Fin n)), branchCount B (U *ᵥ s.vec) = branchCount B s.vec := by
  intro hinv
  have hn0 : 0 < n := by omega
  have hconst := unitary_invariant_const (fun s : UnitState (Fin n) => branchCount B s.vec)
    (fun U hU s => hinv U hU s) (B.unitState ⟨0, hn0⟩) (uniformInBasis hn0 B)
  have h1 : branchCount B (B.unitState ⟨0, hn0⟩).vec = 1 := branchCount_basis_vec B ⟨0, hn0⟩
  have h2 : branchCount B (uniformInBasis hn0 B).vec = n := branchCount_uniformInBasis hn0 B
  omega

/-- **Item 3 (Consequence for branch weights, unitary invariance):** for `n ≥ 2` and any
orthonormal basis `B`, the multiset of branch weights is not invariant under unitaries. -/
theorem branchWeights_not_unitary_invariant {n : ℕ} (hn : 2 ≤ n) (B : ONBasis (Fin n)) :
    ¬ ∀ (U : Matrix (Fin n) (Fin n) ℂ), EntanglementSharedStructure.IsUnitary U →
      ∀ (s : UnitState (Fin n)), branchWeights B (U *ᵥ s.vec) = branchWeights B s.vec := by
  intro hinv
  have hn0 : 0 < n := by omega
  have hconst := unitary_invariant_const (fun s : UnitState (Fin n) => branchWeights B s.vec)
    (fun U hU s => hinv U hU s) (B.unitState ⟨0, hn0⟩) (uniformInBasis hn0 B)
  have hmem := (one_mem_branchWeights_basis_vec hn0 B).1
  rw [show B.vec ⟨0, hn0⟩ = (B.unitState ⟨0, hn0⟩).vec from rfl, hconst] at hmem
  exact (one_not_mem_branchWeights_uniform hn B).1 hmem

/-- **Item 3 (Consequence for nonzero branch weights, unitary invariance):** for `n ≥ 2` and
any orthonormal basis `B`, the multiset of nonzero branch weights is not unitary-invariant. -/
theorem nonzeroBranchWeights_not_unitary_invariant {n : ℕ} (hn : 2 ≤ n) (B : ONBasis (Fin n)) :
    ¬ ∀ (U : Matrix (Fin n) (Fin n) ℂ), EntanglementSharedStructure.IsUnitary U →
      ∀ (s : UnitState (Fin n)),
        nonzeroBranchWeights B (U *ᵥ s.vec) = nonzeroBranchWeights B s.vec := by
  intro hinv
  have hn0 : 0 < n := by omega
  have hconst := unitary_invariant_const
    (fun s : UnitState (Fin n) => nonzeroBranchWeights B s.vec)
    (fun U hU s => hinv U hU s) (B.unitState ⟨0, hn0⟩) (uniformInBasis hn0 B)
  have hmem := (one_mem_branchWeights_basis_vec hn0 B).2
  rw [show B.vec ⟨0, hn0⟩ = (B.unitState ⟨0, hn0⟩).vec from rfl, hconst] at hmem
  exact (one_not_mem_branchWeights_uniform hn B).2 hmem

/-- **Item 3 (Not a function of the state alone — branch count):** for `n ≥ 2`, no function
of a unit state alone recovers `branchCount B s.vec` across all orthonormal bases `B`. -/
theorem branchCount_not_function_of_state_alone {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ f : UnitState (Fin n) → ℕ,
      ∀ (B : ONBasis (Fin n)) (s : UnitState (Fin n)), f s = branchCount B s.vec := by
  rintro ⟨f, hf⟩
  have hn0 : 0 < n := by omega
  let s : UnitState (Fin n) := stdUnitState (⟨0, hn0⟩ : Fin n)
  have h1 : f s = 1 := (hf (ONBasis.std (Fin n)) s).trans (branchCount_std_single (⟨0, hn0⟩ : Fin n))
  have h2 : f s = n := (hf (dftBasis n hn0) s).trans (branchCount_dftBasis_zero n hn0)
  omega

/-- **Item 3 (Not a function of the state alone — branch weights):** for `n ≥ 2`, no function
of a unit state alone recovers `branchWeights B s.vec` across all orthonormal bases `B`. -/
theorem branchWeights_not_function_of_state_alone {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ f : UnitState (Fin n) → Multiset ℝ,
      ∀ (B : ONBasis (Fin n)) (s : UnitState (Fin n)), f s = branchWeights B s.vec := by
  rintro ⟨f, hf⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  let s : UnitState (Fin n) := stdUnitState (⟨0, hn0⟩ : Fin n)
  have heq : branchWeights (ONBasis.std (Fin n)) s.vec =
      branchWeights (dftBasis n hn0) s.vec :=
    (hf (ONBasis.std (Fin n)) s).symm.trans (hf (dftBasis n hn0) s)
  have hmem : (1 : ℝ) ∈ branchWeights (ONBasis.std (Fin n)) s.vec :=
    (one_mem_branchWeights_basis_vec hn0 (ONBasis.std (Fin n))).1
  rw [heq] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
  rw [dftBasis_coeff_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_pow, one_pow, Real.sq_sqrt hnR.le] at hj
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  field_simp [hnR.ne'] at hj
  linarith

/-- **Item 3 (Not a function of the state alone — nonzero branch weights):** for `n ≥ 2`,
no function of a unit state alone recovers `nonzeroBranchWeights B s.vec` across all
orthonormal bases `B`. -/
theorem nonzeroBranchWeights_not_function_of_state_alone {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ f : UnitState (Fin n) → Multiset ℝ,
      ∀ (B : ONBasis (Fin n)) (s : UnitState (Fin n)), f s = nonzeroBranchWeights B s.vec := by
  rintro ⟨f, hf⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  let s : UnitState (Fin n) := stdUnitState (⟨0, hn0⟩ : Fin n)
  have heq : nonzeroBranchWeights (ONBasis.std (Fin n)) s.vec =
      nonzeroBranchWeights (dftBasis n hn0) s.vec :=
    (hf (ONBasis.std (Fin n)) s).symm.trans (hf (dftBasis n hn0) s)
  have hmem : (1 : ℝ) ∈ nonzeroBranchWeights (ONBasis.std (Fin n)) s.vec :=
    (one_mem_branchWeights_basis_vec hn0 (ONBasis.std (Fin n))).2
  rw [heq] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
  rw [dftBasis_coeff_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_pow, one_pow, Real.sq_sqrt hnR.le] at hj
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  field_simp [hnR.ne'] at hj
  linarith

end NoBasisFreeStructure

/-! ## Section 4: Registration fixes the branches -/

section Registration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pure-state rank-one operator `|ψ⟩⟨ψ| = vecMulVec ψ (star ψ)`. -/
def pureStateMat (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- Number of nonzero diagonal entries of a square complex matrix. -/
def nonzeroDiagCount (ρ : Matrix ι ι ℂ) : ℕ :=
  (Finset.univ.filter fun i : ι => ρ i i ≠ 0).card

/-- Conjugating `pureStateMat ψ` by `B.unitaryᴴ` expresses `|ψ⟩⟨ψ|` in the basis `B`. -/
theorem pureStateMat_coeff (B : ONBasis ι) (ψ : ι → ℂ) :
    B.unitaryᴴ * pureStateMat ψ * B.unitary = pureStateMat (B.coeff ψ) := by
  ext i j
  simp only [pureStateMat, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    B.coeff_eq_conjTranspose_mulVec, Matrix.mulVec, dotProduct]
  calc
    ∑ l : ι, (∑ k : ι, B.unitaryᴴ i k * (ψ k * star (ψ l))) * B.unitary l j
        = ∑ l : ι, (∑ k : ι, B.unitaryᴴ i k * ψ k) * (star (ψ l) * B.unitary l j) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k : ι, B.unitaryᴴ i k * ψ k) * (∑ l : ι, star (ψ l) * B.unitary l j) :=
          (Finset.mul_sum _ _ _).symm
    _ = (∑ k : ι, B.unitaryᴴ i k * ψ k) * star (∑ l : ι, B.unitaryᴴ j l * ψ l) := by
          congr 1
          simp only [star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
          refine Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- Standard measurement coupling unitary in an arbitrary orthonormal basis `B` on `ι × ι`:
conjugates `MeasurementAsErasure.measurementUnitary id b₀` by `B.unitary ⊗ₖ 1`. -/
def basisMeasurementUnitary (B : ONBasis ι) (b₀ : ι) : Matrix (ι × ι) (ι × ι) ℂ :=
  (B.unitary ⊗ₖ (1 : Matrix ι ι ℂ)) *
    MeasurementAsErasure.measurementUnitary id b₀ *
    (B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ))

/-- `U ⊗ₖ 1` is unitary whenever `U` is unitary. -/
theorem kronecker_one_isUnitary {β : Type*} [Fintype β] [DecidableEq β]
    {U : Matrix ι ι ℂ} (hU : EntanglementSharedStructure.IsUnitary U) :
    EntanglementSharedStructure.IsUnitary (U ⊗ₖ (1 : Matrix β β ℂ)) := by
  constructor
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU.1, Matrix.one_mul, Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU.2, Matrix.one_mul, Matrix.one_kronecker_one]

/-- `basisMeasurementUnitary B b₀` is unitary on `ι × ι`. -/
theorem basisMeasurementUnitary_isUnitary (B : ONBasis ι) (b₀ : ι) :
    EntanglementSharedStructure.IsUnitary (basisMeasurementUnitary B b₀) := by
  have hB : EntanglementSharedStructure.IsUnitary (B.unitary ⊗ₖ (1 : Matrix ι ι ℂ)) :=
    kronecker_one_isUnitary B.unitary_isUnitary
  have hB' : EntanglementSharedStructure.IsUnitary (B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) :=
    kronecker_one_isUnitary (isUnitary_conjTranspose B.unitary_isUnitary)
  have hM : EntanglementSharedStructure.IsUnitary
      (MeasurementAsErasure.measurementUnitary (id : ι → ι) b₀) :=
    MeasurementAsErasure.measurementUnitary_isUnitary id b₀
  exact isUnitary_mul (isUnitary_mul hB hM) hB'

/-- Post-coupling joint system–record state for a pure state `ψ` measured in orthonormal
basis `B` with initial record state `b₀`. -/
def basisMeasurementDilation (B : ONBasis ι) (b₀ : ι) (ψ : ι → ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  basisMeasurementUnitary B b₀ *
    MeasurementAsErasure.initialJointState (pureStateMat ψ) b₀ *
    (basisMeasurementUnitary B b₀)ᴴ

/-- Conjugating `initialJointState ρ b₀` by `Uᴴ ⊗ₖ 1` transforms the system factor by `Uᴴ ρ U`. -/
theorem conj_initialJointState (U : Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (b₀ : ι) :
    (Uᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) * MeasurementAsErasure.initialJointState ρ b₀ *
      (U ⊗ₖ (1 : Matrix ι ι ℂ)) =
    MeasurementAsErasure.initialJointState (Uᴴ * ρ * U) b₀ := by
  unfold MeasurementAsErasure.initialJointState
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- `basisMeasurementDilation B b₀ ψ` is locally unitarily equivalent (on the system factor)
to `MeasurementAsErasure.measurementDilation id b₀ (pureStateMat (B.coeff ψ))`. -/
theorem basisMeasurementDilation_eq (B : ONBasis ι) (b₀ : ι) (ψ : ι → ℂ) :
    basisMeasurementDilation B b₀ ψ =
      (B.unitary ⊗ₖ (1 : Matrix ι ι ℂ)) *
        MeasurementAsErasure.measurementDilation id b₀ (pureStateMat (B.coeff ψ)) *
        (B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  unfold basisMeasurementDilation basisMeasurementUnitary MeasurementAsErasure.measurementDilation
  have hconj :
      ((B.unitary ⊗ₖ (1 : Matrix ι ι ℂ)) *
        MeasurementAsErasure.measurementUnitary id b₀ *
        (B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ)))ᴴ =
      (B.unitary ⊗ₖ (1 : Matrix ι ι ℂ)) *
        (MeasurementAsErasure.measurementUnitary id b₀)ᴴ *
        (B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
  rw [hconj]
  calc
    (B.unitary ⊗ₖ (1 : Matrix ι ι ℂ)) * MeasurementAsErasure.measurementUnitary id b₀ *
        (B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *
        MeasurementAsErasure.initialJointState (pureStateMat ψ) b₀ *
        ((B.unitary ⊗ₖ (1 : Matrix ι ι ℂ)) *
          (MeasurementAsErasure.measurementUnitary id b₀)ᴴ *
          (B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ)))
        = (B.unitary ⊗ₖ (1 : Matrix ι ι ℂ)) *
            (MeasurementAsErasure.measurementUnitary id b₀ *
              ((B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *
                MeasurementAsErasure.initialJointState (pureStateMat ψ) b₀ *
                (B.unitary ⊗ₖ (1 : Matrix ι ι ℂ))) *
              (MeasurementAsErasure.measurementUnitary id b₀)ᴴ) *
            (B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
          simp only [Matrix.mul_assoc]
    _ = (B.unitary ⊗ₖ (1 : Matrix ι ι ℂ)) *
          (MeasurementAsErasure.measurementUnitary id b₀ *
            MeasurementAsErasure.initialJointState (pureStateMat (B.coeff ψ)) b₀ *
            (MeasurementAsErasure.measurementUnitary id b₀)ᴴ) *
          (B.unitaryᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
          rw [conj_initialJointState, pureStateMat_coeff]

/-- Partial trace over the left factor is invariant under unitary conjugation `U ⊗ₖ 1`
on the traced-out left factor. -/
theorem partialTraceLeft_conj_kronecker_one {β : Type*} [Fintype β] [DecidableEq β]
    {U : Matrix ι ι ℂ} (hU : EntanglementSharedStructure.IsUnitary U)
    (X : Matrix (ι × β) (ι × β) ℂ) :
    MeasurementAsErasure.partialTraceLeft
        ((U ⊗ₖ (1 : Matrix β β ℂ)) * X * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))) =
      MeasurementAsErasure.partialTraceLeft X := by
  ext b₁ b₂
  simp only [MeasurementAsErasure.partialTraceLeft, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hinner : ∀ i : ι,
      (∑ x : ι, ∑ y : β,
        (∑ k : ι, ∑ r : β, (U i k * if b₁ = r then (1 : ℂ) else 0) * X (k, r) (x, y)) *
          (Uᴴ x i * if y = b₂ then 1 else 0)) =
      ∑ x : ι, ∑ k : ι, U i k * X (k, b₁) (x, b₂) * Uᴴ x i := by
    intro i
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single b₂]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hmem; exact absurd (Finset.mem_univ b₁) hmem
    · intro y _ hy
      simp [hy]
    · intro hmem; exact absurd (Finset.mem_univ b₂) hmem
  simp_rw [hinner]
  calc
    ∑ i : ι, ∑ x : ι, ∑ k : ι, U i k * X (k, b₁) (x, b₂) * Uᴴ x i
        = ∑ x : ι, ∑ k : ι, (∑ i : ι, Uᴴ x i * U i k) * X (k, b₁) (x, b₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ x : ι, ∑ k : ι, (if x = k then (1 : ℂ) else 0) * X (k, b₁) (x, b₂) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
          have hEntry := congrFun (congrFun hU.2 x) k
          simp only [Matrix.mul_apply, Matrix.one_apply] at hEntry
          rw [hEntry]
    _ = ∑ x : ι, X (x, b₁) (x, b₂) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro hmem; exact absurd (Finset.mem_univ x) hmem

/-- Tracing out the unread system from `MeasurementAsErasure.measurementDilation id b₀`
applied to `pureStateMat (B.coeff ψ)` gives the diagonal record state `diag(‖c_i‖²)`. -/
theorem partialTraceLeft_measurementDilation_pure (B : ONBasis ι) (b₀ : ι) (ψ : ι → ℂ) :
    MeasurementAsErasure.partialTraceLeft
        (MeasurementAsErasure.measurementDilation (id : ι → ι) b₀ (pureStateMat (B.coeff ψ))) =
      Matrix.diagonal (fun i : ι => ((‖B.coeff ψ i‖ ^ 2 : ℝ) : ℂ)) := by
  rw [MeasurementAsErasure.partialTraceLeft_measurementDilation]
  congr 1
  ext b
  rw [MeasurementAsErasure.trace_blockProj_mul]
  rw [Finset.sum_eq_single b]
  · simp only [id_eq, ↓reduceIte, pureStateMat, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro i _ hi
    simp [hi]
  · intro hmem; exact absurd (Finset.mem_univ b) hmem

/-- Tracing out the record register from `MeasurementAsErasure.measurementDilation id b₀`
applied to `pureStateMat (B.coeff ψ)` gives the same diagonal state `diag(‖c_i‖²)` in the
measured basis. -/
theorem partialTraceRight_measurementDilation_pure (B : ONBasis ι) (b₀ : ι) (ψ : ι → ℂ) :
    MeasurementAsErasure.partialTraceRight
        (MeasurementAsErasure.measurementDilation (id : ι → ι) b₀ (pureStateMat (B.coeff ψ))) =
      Matrix.diagonal (fun i : ι => ((‖B.coeff ψ i‖ ^ 2 : ℝ) : ℂ)) := by
  rw [MeasurementAsErasure.partialTraceRight_measurementDilation]
  ext i j
  rw [MeasurementAsErasure.pinch_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp [pureStateMat, Matrix.vecMulVec_apply, Pi.star_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  · simp [h]

/-- Tracing out the unread system from `basisMeasurementDilation B b₀ ψ` yields the diagonal
record state `diag(‖⟨e_i, ψ⟩‖²)` in the record basis. -/
theorem partialTraceLeft_basisMeasurementDilation (B : ONBasis ι) (b₀ : ι) (ψ : ι → ℂ) :
    MeasurementAsErasure.partialTraceLeft (basisMeasurementDilation B b₀ ψ) =
      Matrix.diagonal (fun i : ι => ((‖B.coeff ψ i‖ ^ 2 : ℝ) : ℂ)) := by
  rw [basisMeasurementDilation_eq,
    partialTraceLeft_conj_kronecker_one B.unitary_isUnitary,
    partialTraceLeft_measurementDilation_pure]

/-- **Item 4 (Registration fixes the branches):** after coupling a vector `ψ` to a record
system in orthonormal basis `B` (`basisMeasurementDilation B b₀ ψ`, built from
`MeasurementAsErasure.measurementUnitary` and `initialJointState`) and tracing out the
unread system via `MeasurementAsErasure.partialTraceLeft`, the reduced record state `ρ_rec`
is diagonal in the record basis, its diagonal entries are the exact branch weights
`‖⟨e_i, ψ⟩‖²`, and its number of nonzero diagonal entries (and matrix rank) equals
`branchCount B ψ`. -/
theorem registration_fixes_branches (B : ONBasis ι) (b₀ : ι) (ψ : ι → ℂ) :
    let ρ_rec := MeasurementAsErasure.partialTraceLeft (basisMeasurementDilation B b₀ ψ)
    ρ_rec = Matrix.diagonal (fun i : ι => ((‖B.coeff ψ i‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ i j : ι, i ≠ j → ρ_rec i j = 0) ∧
    nonzeroDiagCount ρ_rec = branchCount B ψ ∧
    ρ_rec.rank = branchCount B ψ ∧
    Finset.univ.val.map (fun i : ι => (ρ_rec i i).re) = branchWeights B ψ := by
  dsimp only
  have hdiag := partialTraceLeft_basisMeasurementDilation B b₀ ψ
  have hiff : ∀ i : ι,
      (((‖B.coeff ψ i‖ ^ 2 : ℝ) : ℂ) ≠ 0) ↔ B.coeff ψ i ≠ 0 := by
    intro i
    rw [ne_eq, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  have hfilt :
      Finset.univ.filter (fun i : ι =>
        (Matrix.diagonal (fun j : ι => ((‖B.coeff ψ j‖ ^ 2 : ℝ) : ℂ))) i i ≠ 0) =
      Finset.univ.filter (fun i : ι => B.coeff ψ i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.diagonal_apply_eq]
    exact hiff i
  refine ⟨hdiag, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hdiag, Matrix.diagonal_apply_ne _ hij]
  · rw [nonzeroDiagCount, hdiag, hfilt, branchCount]
  · rw [hdiag, Matrix.rank_diagonal, Fintype.card_subtype, branchCount]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff i
  · rw [hdiag]
    unfold branchWeights
    refine congrArg (fun f => Finset.univ.val.map f) ?_
    ext i
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re]

end Registration

/-! ## Section 5: Item 1 as a `StatAudit.BlindSpot` -/

section BlindSpotAudit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two unit states are unitarily equivalent if some unitary matrix maps one to the other. -/
def UnitaryEquiv (s₁ s₂ : UnitState ι) : Prop :=
  ∃ U : Matrix ι ι ℂ, EntanglementSharedStructure.IsUnitary U ∧ U *ᵥ s₁.vec = s₂.vec

/-- Setoid of unitary equivalence on `UnitState ι`. -/
def unitarySetoid (ι : Type*) [Fintype ι] [DecidableEq ι] : Setoid (UnitState ι) where
  r := UnitaryEquiv
  iseqv :=
    { refl := fun s => ⟨1, isUnitary_one, Matrix.one_mulVec s.vec⟩
      symm := fun {s₁ s₂} ⟨U, hU, hUs⟩ =>
        ⟨Uᴴ, isUnitary_conjTranspose hU, by
          rw [← hUs, Matrix.mulVec_mulVec, hU.2, Matrix.one_mulVec]⟩
      trans := fun {s₁ s₂ s₃} ⟨U, hU, hUs⟩ ⟨V, hV, hVs⟩ =>
        ⟨V * U, isUnitary_mul hV hU, by
          rw [← Matrix.mulVec_mulVec, hUs, hVs]⟩ }

/-- The quotient of unit states by unitary change of basis. -/
abbrev UnitaryOrbit (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Quotient (unitarySetoid ι)

/-- The statistic "state vector up to unitary change of basis". -/
def stateUpToUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    UnitState ι → UnitaryOrbit ι :=
  Quotient.mk (unitarySetoid ι)

/-- The property "has at least two branches" relative to an orthonormal basis `B`. -/
def HasAtLeastTwoBranches (B : ONBasis ι) (s : UnitState ι) : Prop :=
  2 ≤ branchCount B s.vec

/-- A state paired with a chosen orthonormal basis (cut). -/
structure FramedState (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Underlying unit state vector. -/
  state : UnitState ι
  /-- Chosen orthonormal basis. -/
  basis : ONBasis ι

/-- A framed state has at least two branches when its state has branch count `≥ 2` in its basis. -/
def FramedState.HasAtLeastTwoBranches (x : FramedState ι) : Prop :=
  2 ≤ branchCount x.basis x.state.vec

/-- **Item 5 (`BlindSpot` on unit states):** for `n ≥ 2` and any orthonormal basis `B`,
the statistic "state vector up to unitary change of basis" has a `StatAudit.BlindSpot`
for "has at least two branches". -/
theorem branchCount_blindSpot {n : ℕ} (hn : 2 ≤ n) (B : ONBasis (Fin n)) :
    StatAudit.BlindSpot (stateUpToUnitary (Fin n)) (HasAtLeastTwoBranches B) := by
  have hn0 : 0 < n := by omega
  let a := uniformInBasis hn0 B
  let b := B.unitState ⟨0, hn0⟩
  have hsame : stateUpToUnitary (Fin n) a = stateUpToUnitary (Fin n) b := by
    unfold stateUpToUnitary
    apply Quotient.sound
    exact EntanglementSharedStructure.exists_unitary_mulVec_eq a.norm_eq_one b.norm_eq_one
  have ha : HasAtLeastTwoBranches B a := by
    unfold HasAtLeastTwoBranches
    rw [branchCount_uniformInBasis hn0 B]
    exact hn
  have hb : ¬ HasAtLeastTwoBranches B b := by
    unfold HasAtLeastTwoBranches
    rw [show b.vec = B.vec ⟨0, hn0⟩ from rfl, branchCount_basis_vec B ⟨0, hn0⟩]
    omega
  exact StatAudit.BlindSpot.ofPair a b hsame ha hb

/-- Corollary of `branchCount_blindSpot`: no predicate on the state vector up to unitary
change of basis decides "has at least two branches". -/
theorem branchCount_not_decidable_up_to_unitary {n : ℕ} (hn : 2 ≤ n) (B : ONBasis (Fin n)) :
    ¬ ∃ g : UnitaryOrbit (Fin n) → Prop,
      ∀ s : UnitState (Fin n), g (stateUpToUnitary (Fin n) s) ↔ HasAtLeastTwoBranches B s :=
  (branchCount_blindSpot hn B).not_decidable_by_stat

/-- **Item 5 (`BlindSpot` on state-and-basis pairs, raw state):** for `n ≥ 2`, even the
exact state vector (without modding out unitaries) has a `StatAudit.BlindSpot` for
"has at least two branches", witnessed directly by `e₀` in `dftBasis` vs `std`. -/
theorem framedState_blindSpot_of_state {n : ℕ} (hn : 2 ≤ n) :
    StatAudit.BlindSpot (FramedState.state (ι := Fin n)) FramedState.HasAtLeastTwoBranches := by
  have hn0 : 0 < n := by omega
  let s : UnitState (Fin n) := stdUnitState (⟨0, hn0⟩ : Fin n)
  refine StatAudit.BlindSpot.ofPair ⟨s, dftBasis n hn0⟩ ⟨s, ONBasis.std (Fin n)⟩ rfl ?_ ?_
  · unfold FramedState.HasAtLeastTwoBranches
    rw [branchCount_dftBasis_zero n hn0]
    exact hn
  · unfold FramedState.HasAtLeastTwoBranches
    dsimp only [s, stdUnitState]
    rw [branchCount_std_single (⟨0, hn0⟩ : Fin n)]
    omega

/-- **Item 5 (`BlindSpot` on state-and-basis pairs, state up to unitary):** post-processing
`FramedState.state` by `stateUpToUnitary` preserves the blind spot for "has at least two
branches". -/
theorem framedState_blindSpot_of_unitaryOrbit {n : ℕ} (hn : 2 ≤ n) :
    StatAudit.BlindSpot
      (fun x : FramedState (Fin n) => stateUpToUnitary (Fin n) x.state)
      FramedState.HasAtLeastTwoBranches :=
  (framedState_blindSpot_of_state hn).comp (stateUpToUnitary (Fin n))

/-- Corollary: no predicate on the state vector up to unitary change of basis decides
whether a framed state has at least two branches. -/
theorem framedState_not_decidable_up_to_unitary {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ g : UnitaryOrbit (Fin n) → Prop,
      ∀ x : FramedState (Fin n),
        g (stateUpToUnitary (Fin n) x.state) ↔ x.HasAtLeastTwoBranches :=
  (framedState_blindSpot_of_unitaryOrbit hn).not_decidable_by_stat

end BlindSpotAudit

end

end Unification.BranchesAreCutRelative
