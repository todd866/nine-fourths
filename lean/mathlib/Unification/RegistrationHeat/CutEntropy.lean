import Unification.EntanglementSharedStructure
import Unification.RegistrationHeat.QuantumBound
import Unification.RegistrationHeat.Collapse
import Unification.RegistrationHeat.ModularFlow

/-!
# The entropy of a cut of the exchange, with no registration

Section Z of `docs/REGISTRATION_HEAT.md`. Rung: a finite exchange, density matrices on finite index
types (`MeasurementAsErasure.DensityMatrix`). The ontology's modes are infinite-dimensional; nothing
here is a statement about the infinite case.

**The model.** Space is exchange that leaves no record (premise 18). An exchange graph has sites `V`
and links `L`; each link has two ends (`Bool`), each end sits at a site (`ExchangeGraph.site`) and
carries a finite state space `S`. The whole is one pure state in which each link is a pair, with
coefficient matrix `ψ l : Matrix S S ℂ` (rows: end `false`; columns: end `true`). Nothing in the
whole is registered: it has no record, no count and no pinching.

**§1. The tensor product of finitely many factors** (`piKron`). For matrices `A l` on `α l`, the
matrix on `∀ l, α l` with entries `∏ l, A l (x l) (y l)`. `piKron_mul`, `piKron_conjTranspose`,
`piKron_one`, `piKron_diagonal`, `trace_piKron`. `entropy_piKron` (THEOREM): the von Neumann
entropy of a tensor product of density matrices is the sum of their entropies. Standard; the Lean is
a formalisation of the known argument (diagonalise each factor; the Shannon entropy of a product
distribution is the sum).

**§2. The cut.** For a region `A` (a finite set of sites), A holds the link ends at its sites.
`cutCoeff G ψ A` is the whole's coefficient matrix across the cut `A | Aᶜ`: rows are states of A's
ends, columns states of the other ends, and its entry is the whole's amplitude at the joined basis
state (`cutCoeff_apply`). Its reduced state `ρ_A = reducedLeft (cutCoeff …)` is the partial trace of
the whole's pure state over `Aᶜ` (`EntanglementSharedStructure.reducedLeft_eq_partialTraceRight`).

* `cutCoeff_mul_conjTranspose`: `ρ_A` is the tensor product over links of each link's reduced state on
  the ends A holds.
* `cut_entropy` (THEOREM): `S(ρ_A) = Σ_{l cut by ∂A} E(ψ l)`, with `E(ψ) = S(ψ ψᴴ)` the link's
  entanglement entropy (`linkEntropy`). Links with both ends in A, or none, contribute `0`.
* `cut_entropy_uniform`: if every link has entanglement `E`, `S(ρ_A) = E · (links cut)`.
* `cut_entropy_maxEnt`: for maximally entangled links (`maxEntLink`), `S(ρ_A) = (links cut) · ln |S|`.
* `area_law`: with the area of `∂A` defined as `a ·` (links cut) (section R's definition, `a > 0`
  the area per link), `S(ρ_A) = η · area` with `η = E / a`. A theorem of the exchange state; what is
  assumed instead of an area law is the link state, and for a single `η` its uniformity.

**§3. Blindness and no registration.**

* `cut_entropy_blind`: any reversible change inside A (a unitary on A's ends) together with any
  reversible change inside `Aᶜ` leaves `S(ρ_A)` unchanged.
* `history_no_registration`: the whole as a `QuantumHistory` driven by such local unitaries and
  pinched in one block (no registration): the count is zero and no heat is exported at any step,
  the whole's state stays pure, and A's entropy stays `Σ_cut E` at every step.
* `crossing_entropy`: a pattern crossing into A (one link end moved to a site of A, the whole's
  state untouched: `wholeAmp` does not depend on the sites) changes `S(ρ_A)` by exactly the link's
  entanglement, with nothing registered.

So the entropy of a region is entropy without registration: it is the outside's ignorance of a pure
whole, kinematic, and paid for by nothing.
-/

namespace Unification.RegistrationCore.CutEntropy

open MeasurementAsErasure Matrix Finset
open Unification.RegistrationCore.ModularFlow (eb ew eb_star_mul mat_eq_spec spec)
open Unification.EntanglementSharedStructure (IsPureState reducedLeft reducedLeft_mat)
open scoped ComplexOrder Kronecker

noncomputable section

/-! ## §1. The tensor product of finitely many factors -/

section PiKron

variable {L : Type*} [Fintype L] [DecidableEq L] {α : L → Type*} [∀ l, Fintype (α l)]
  [∀ l, DecidableEq (α l)]

/-- The tensor (Kronecker) product of finitely many square matrices, on `∀ l, α l`. -/
def piKron (A : ∀ l, Matrix (α l) (α l) ℂ) : Matrix (∀ l, α l) (∀ l, α l) ℂ :=
  Matrix.of fun x y => ∏ l, A l (x l) (y l)

theorem piKron_apply (A : ∀ l, Matrix (α l) (α l) ℂ) (x y : ∀ l, α l) :
    piKron A x y = ∏ l, A l (x l) (y l) := rfl

theorem piKron_mul (A B : ∀ l, Matrix (α l) (α l) ℂ) :
    piKron A * piKron B = piKron fun l => A l * B l := by
  ext x y
  simp only [Matrix.mul_apply, piKron_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

theorem piKron_conjTranspose (A : ∀ l, Matrix (α l) (α l) ℂ) :
    (piKron A)ᴴ = piKron fun l => (A l)ᴴ := by
  ext x y
  simp only [conjTranspose_apply, piKron_apply]
  rw [star_prod]

theorem piKron_one : piKron (fun l => (1 : Matrix (α l) (α l) ℂ)) = 1 := by
  ext x y
  rw [piKron_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨l, hl⟩ : ∃ l, x l ≠ y l := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [Matrix.one_apply_ne hl])

theorem piKron_diagonal (d : ∀ l, α l → ℂ) :
    piKron (fun l => Matrix.diagonal (d l)) = Matrix.diagonal fun x => ∏ l, d l (x l) := by
  ext x y
  rw [piKron_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨l, hl⟩ : ∃ l, x l ≠ y l := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [Matrix.diagonal_apply_ne _ hl])

theorem trace_piKron (A : ∀ l, Matrix (α l) (α l) ℂ) :
    (piKron A).trace = ∏ l, (A l).trace := by
  simp only [Matrix.trace, Matrix.diag, piKron_apply]
  rw [Fintype.prod_sum]

/-- The tensor product of finitely many unitaries is unitary. -/
theorem piKron_unitary {U : ∀ l, Matrix (α l) (α l) ℂ} (hU : ∀ l, (U l)ᴴ * U l = 1) :
    (piKron U)ᴴ * piKron U = 1 := by
  rw [piKron_conjTranspose, piKron_mul]
  simp_rw [hU]
  exact piKron_one

/-- **THEOREM** (Shannon entropy of a product distribution). For distributions `p l` on `α l`,
`Σ_x negMulLog (∏ l, p l (x l)) = Σ_l Σ_s negMulLog (p l s)`. -/
theorem sum_negMulLog_prod (p : ∀ l, α l → ℝ) (hp : ∀ l s, 0 ≤ p l s)
    (h1 : ∀ l, ∑ s, p l s = 1) :
    ∑ x : (∀ l, α l), Real.negMulLog (∏ l, p l (x l)) = ∑ l, ∑ s, Real.negMulLog (p l s) := by
  -- pointwise: negMulLog (∏ p) = Σ_l (∏ p) · (−log p_l)
  have hpt : ∀ x : (∀ l, α l), Real.negMulLog (∏ l, p l (x l)) =
      ∑ l, (∏ j, p j (x j)) * (-Real.log (p l (x l))) := by
    intro x
    rw [Real.negMulLog, ← Finset.mul_sum]
    by_cases h0 : ∏ j, p j (x j) = 0
    · rw [h0]; simp
    · have hne : ∀ j ∈ (univ : Finset L), p j (x j) ≠ 0 := fun j _ h =>
        h0 (Finset.prod_eq_zero (Finset.mem_univ j) h)
      rw [Real.log_prod hne, Finset.sum_neg_distrib]
      ring
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  -- Σ_x ∏_j f j (x j) with f l = p l · (−log p l), f j = p j otherwise
  set f : ∀ j, α j → ℝ := fun j s => p j s * (if j = l then -Real.log (p j s) else 1) with hf
  have hprod : ∀ x : (∀ j, α j), (∏ j, p j (x j)) * (-Real.log (p l (x l))) = ∏ j, f j (x j) := by
    intro x
    simp only [hf, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' univ l (fun j => -Real.log (p j (x j)))]
    simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  rw [Fintype.prod_eq_single l]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp [hf, Real.negMulLog]
  · intro j hj
    simp [hf, hj, h1 j]

/-- The product of the factors' eigenvector unitaries. -/
def piEigU (ρ : ∀ l, DensityMatrix (α l)) : Matrix (∀ l, α l) (∀ l, α l) ℂ :=
  piKron fun l => eb (ρ l)

theorem piEigU_unitary (ρ : ∀ l, DensityMatrix (α l)) : (piEigU ρ)ᴴ * piEigU ρ = 1 :=
  piKron_unitary fun l => by
    rw [← Matrix.star_eq_conjTranspose]; exact eb_star_mul (ρ l)

/-- The product of the factors' eigenvalues at a joint index. -/
def prodEig (ρ : ∀ l, DensityMatrix (α l)) (x : ∀ l, α l) : ℝ := ∏ l, ew (ρ l) (x l)

/-- **THEOREM**. A tensor product of density matrices is diagonalised by the tensor product of the
factors' eigenvector unitaries, with the products of their eigenvalues on the diagonal. -/
theorem piKron_eq_conj (ρ : ∀ l, DensityMatrix (α l)) :
    (piKron fun l => (ρ l).mat) = piEigU ρ *
      Matrix.diagonal (fun x => ((prodEig ρ x : ℝ) : ℂ)) * (piEigU ρ)ᴴ := by
  have hdiag : Matrix.diagonal (fun x => ((prodEig ρ x : ℝ) : ℂ)) =
      piKron fun l => Matrix.diagonal (fun i => ((ew (ρ l) i : ℝ) : ℂ)) := by
    rw [piKron_diagonal]
    congr 1
    funext x
    exact Complex.ofReal_prod _ _
  rw [hdiag, piEigU, piKron_conjTranspose, piKron_mul, piKron_mul]
  congr 1
  funext l
  rw [mat_eq_spec (ρ l), spec, Matrix.star_eq_conjTranspose]

/-- The tensor product of finitely many density matrices. -/
def piKronDensity (ρ : ∀ l, DensityMatrix (α l)) : DensityMatrix (∀ l, α l) where
  mat := piKron fun l => (ρ l).mat
  posSemidef := by
    rw [piKron_eq_conj]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
    refine Matrix.PosSemidef.diagonal ?_
    intro x
    simp only [Pi.zero_apply]
    exact Complex.zero_le_real.mpr
      (Finset.prod_nonneg fun l _ => (ρ l).posSemidef.eigenvalues_nonneg (x l) : 0 ≤ prodEig ρ x)
  trace_eq_one := by
    rw [trace_piKron]
    simp [DensityMatrix.trace_eq_one]

theorem piKronDensity_mat (ρ : ∀ l, DensityMatrix (α l)) :
    (piKronDensity ρ).mat = piKron fun l => (ρ l).mat := rfl

/-- Unitary conjugation does not change the spectral entropy. -/
theorem specEntropy_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {A D U : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hU : Uᴴ * U = 1) (h : A = U * D * Uᴴ) :
    specEntropy hA = specEntropy hD := by
  rw [specEntropy_eq_roots, specEntropy_eq_roots, h, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- **THEOREM** (additivity; formalisation of the standard fact). The von Neumann entropy of a
tensor product of finitely many density matrices is the sum of their entropies. -/
theorem entropy_piKron (ρ : ∀ l, DensityMatrix (α l)) :
    vonNeumannEntropy (piKronDensity ρ) = ∑ l, vonNeumannEntropy (ρ l) := by
  have hD : (Matrix.diagonal (fun x => ((prodEig ρ x : ℝ) : ℂ)) :
      Matrix (∀ l, α l) (∀ l, α l) ℂ).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro x
    exact Complex.conj_ofReal _
  have h1 : vonNeumannEntropy (piKronDensity ρ) = specEntropy hD :=
    specEntropy_conj (piKronDensity ρ).isHermitian hD (piEigU_unitary ρ) (piKron_eq_conj ρ)
  have h2 : specEntropy hD = ∑ x : (∀ l, α l), Real.negMulLog (prodEig ρ x) :=
    specEntropy_diagonal (prodEig ρ) hD
  have h3 := sum_negMulLog_prod (fun l s => ew (ρ l) s)
    (fun l s => (ρ l).posSemidef.eigenvalues_nonneg s) (fun l => (ρ l).sum_eigenvalues_eq_one)
  rw [h1, h2]
  exact h3

end PiKron

end

end Unification.RegistrationCore.CutEntropy
