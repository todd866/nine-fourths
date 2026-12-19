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

/-! ## Spectral entropy: three invariances -/

section SpecLemmas

/-- **THEOREM**. Relabelling the rows and columns of `M` by bijections does not change the spectral
entropy of `M Mᴴ`. -/
theorem specEntropy_submatrix {κ μ m n : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [Fintype m] [DecidableEq m] [Fintype n] (M : Matrix m n ℂ) (f : κ ≃ m) (g : μ ≃ n) :
    specEntropy (isHermitian_mul_conjTranspose_self (M.submatrix f g)) =
      specEntropy (isHermitian_mul_conjTranspose_self M) := by
  have h : M.submatrix f g * (M.submatrix f g)ᴴ = (M * Mᴴ).submatrix f f := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv]
  rw [specEntropy_eq_roots, specEntropy_eq_roots, h]
  have h2 : (M * Mᴴ).submatrix f f = Matrix.reindex f.symm f.symm (M * Mᴴ) := rfl
  rw [h2, Matrix.charpoly_reindex]

/-- **THEOREM**. A Hermitian matrix of trace `1` on a one-point index has spectral entropy `0`. -/
theorem specEntropy_unique {κ : Type*} [Fintype κ] [DecidableEq κ] [Unique κ] {H : Matrix κ κ ℂ}
    (hH : H.IsHermitian) (htr : H.trace = 1) : specEntropy hH = 0 := by
  unfold specEntropy
  rw [Fintype.sum_unique]
  have h := hH.trace_eq_sum_eigenvalues
  rw [htr, Fintype.sum_unique] at h
  have h1 : hH.eigenvalues default = 1 := by
    have h' : ((hH.eigenvalues default : ℝ) : ℂ) = 1 := by simpa using h.symm
    exact_mod_cast h'
  rw [h1, Real.negMulLog_one]

/-- **THEOREM**. Transposition does not change the spectral entropy. -/
theorem specEntropy_transpose {κ : Type*} [Fintype κ] [DecidableEq κ] {H : Matrix κ κ ℂ}
    (hH : H.IsHermitian) (hHt : Hᵀ.IsHermitian) : specEntropy hHt = specEntropy hH := by
  rw [specEntropy_eq_roots, specEntropy_eq_roots, Matrix.charpoly_transpose]

end SpecLemmas

/-! ## §2. The exchange and the entropy of its cuts -/

/-- An exchange graph: each link has two ends (`Bool`), and each end sits at a site. A site carries
the state spaces of the link ends at it; no site has a position or a size. -/
structure ExchangeGraph (V L : Type*) where
  site : L → Bool → V

/-- The entanglement entropy of a link pair with coefficient matrix `ψ` (rows: end `false`): the
entropy of either end's reduced state, `S(ψ ψᴴ)` in nats. -/
def linkEntropy {S : Type*} [Fintype S] [DecidableEq S] (ψ : Matrix S S ℂ) : ℝ :=
  specEntropy (isHermitian_mul_conjTranspose_self ψ)

/-- The whole's amplitude at a basis state `x` of every link end: the product over links of the
pair's amplitude. It does not depend on where the ends sit. -/
def wholeAmp {L S : Type*} [Fintype L] (ψ : L → Matrix S S ℂ) (x : L → Bool → S) : ℂ :=
  ∏ l, ψ l (x l false) (x l true)

namespace ExchangeGraph

variable {V L S : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
variable (G : ExchangeGraph V L) (A : Finset V)

/-- The ends of link `l` that the region `A` holds. -/
abbrev Held (l : L) := {b : Bool // G.site l b ∈ A}

/-- The ends of link `l` that the region does not hold. -/
abbrev Rest (l : L) := {b : Bool // ¬ G.site l b ∈ A}

/-- A state of the link's two ends from a state of the ends `A` holds and one of the rest. -/
def join (l : L) (u : G.Held A l → S) (w : G.Rest A l → S) : Bool → S :=
  fun b => if h : G.site l b ∈ A then u ⟨b, h⟩ else w ⟨b, h⟩

/-- One link's coefficient matrix across the cut. -/
def linkCut (ψ : Matrix S S ℂ) (l : L) : Matrix (G.Held A l → S) (G.Rest A l → S) ℂ :=
  Matrix.of fun u w => ψ (G.join A l u w false) (G.join A l u w true)

/-- Joining the region's ends and the rest is a bijection onto the basis states of all link ends. -/
def joinEquiv : ((∀ l, G.Held A l → S) × (∀ l, G.Rest A l → S)) ≃ (L → Bool → S) where
  toFun p := fun l => G.join A l (p.1 l) (p.2 l)
  invFun x := (fun l b => x l b.1, fun l b => x l b.1)
  left_inv p := by
    refine Prod.ext (funext fun l => funext fun b => ?_) (funext fun l => funext fun b => ?_)
    · simp [join, b.2]
    · simp [join, b.2]
  right_inv x := by
    funext l b
    by_cases h : G.site l b ∈ A <;> simp [join, h]

/-- The whole's coefficient matrix across the cut `A | Aᶜ`: its entry at `(y, z)` is the whole's
amplitude at the basis state with `y` on the ends `A` holds and `z` on the rest
(`cutCoeff_eq_whole`). -/
def cutCoeff (ψ : L → Matrix S S ℂ) : Matrix (∀ l, G.Held A l → S) (∀ l, G.Rest A l → S) ℂ :=
  Matrix.of fun y z => ∏ l, G.linkCut A (ψ l) l (y l) (z l)

theorem cutCoeff_eq_whole (ψ : L → Matrix S S ℂ) (y z) :
    G.cutCoeff A ψ y z = wholeAmp ψ (G.joinEquiv A (y, z)) := rfl

/-- **THEOREM**. `ρ_A` factorises over links: `C Cᴴ` is the tensor product of each link's
`c_l c_lᴴ` on the ends `A` holds. -/
theorem cutCoeff_mul_conjTranspose (ψ : L → Matrix S S ℂ) :
    G.cutCoeff A ψ * (G.cutCoeff A ψ)ᴴ =
      piKron fun l => G.linkCut A (ψ l) l * (G.linkCut A (ψ l) l)ᴴ := by
  ext y y'
  simp only [Matrix.mul_apply, conjTranspose_apply, piKron_apply, cutCoeff, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

/-- **THEOREM**. A link's coefficient matrix across the cut is normalised when the link is. -/
theorem linkCut_pure {ψ : Matrix S S ℂ} (hψ : IsPureState ψ) (l : L) :
    IsPureState (G.linkCut A ψ l) := by
  rw [Unification.EntanglementSharedStructure.isPureState_iff_sum_norm_sq] at hψ ⊢
  set e := Equiv.piEquivPiSubtypeProd (fun b => G.site l b ∈ A) (fun _ => S)
  have hj : ∀ u w, G.join A l u w = e.symm (u, w) := fun _ _ => rfl
  calc ∑ u, ∑ w, ‖G.linkCut A ψ l u w‖ ^ 2
      = ∑ p : (G.Held A l → S) × (G.Rest A l → S), ‖ψ (e.symm p false) (e.symm p true)‖ ^ 2 := by
        rw [← Fintype.sum_prod_type']; rfl
    _ = ∑ x : Bool → S, ‖ψ (x false) (x true)‖ ^ 2 :=
        e.symm.sum_comp (fun x : Bool → S => ‖ψ (x false) (x true)‖ ^ 2)
    _ = ∑ p : S × S, ‖ψ p.1 p.2‖ ^ 2 :=
        (Equiv.boolArrowEquivProd S).sum_comp (fun p : S × S => ‖ψ p.1 p.2‖ ^ 2)
    _ = ∑ a, ∑ b, ‖ψ a b‖ ^ 2 := Fintype.sum_prod_type _
    _ = 1 := hψ

/-- **THEOREM**. The whole's coefficient matrix across any cut is normalised when every link is. -/
theorem cutCoeff_pure {ψ : L → Matrix S S ℂ} (hψ : ∀ l, IsPureState (ψ l)) :
    IsPureState (G.cutCoeff A ψ) := by
  unfold IsPureState
  rw [G.cutCoeff_mul_conjTranspose A ψ, trace_piKron]
  exact Finset.prod_eq_one fun l _ => G.linkCut_pure A (hψ l) l

/-- The links cut by the boundary of `A`: exactly one end in `A`. -/
def cutLinks : Finset L := univ.filter fun l => ¬ (G.site l false ∈ A ↔ G.site l true ∈ A)

/-- The reduced state of the region: the partial trace of the whole's pure state over the ends the
region does not hold (`EntanglementSharedStructure.reducedLeft_eq_partialTraceRight`). -/
def reduced (ψ : L → Matrix S S ℂ) (hψ : ∀ l, IsPureState (ψ l)) :
    DensityMatrix (∀ l, G.Held A l → S) :=
  reducedLeft (G.cutCoeff A ψ) (G.cutCoeff_pure A hψ)

/-- **THEOREM** (one link). The entropy of a link's factor of `ρ_A` is the link's entanglement
entropy if the boundary of `A` cuts it, and `0` if `A` holds both ends or neither. -/
theorem linkCut_entropy {ψ : Matrix S S ℂ} (hψ : IsPureState ψ) (l : L) :
    specEntropy (isHermitian_mul_conjTranspose_self (G.linkCut A ψ l)) =
      if ¬ (G.site l false ∈ A ↔ G.site l true ∈ A) then linkEntropy ψ else 0 := by
  have hc : (G.linkCut A ψ l * (G.linkCut A ψ l)ᴴ).trace = 1 := G.linkCut_pure A hψ l
  by_cases h0 : G.site l false ∈ A <;> by_cases h1 : G.site l true ∈ A
  · -- both ends held
    rw [if_neg (not_not.mpr (iff_of_true h0 h1))]
    haveI : IsEmpty (G.Rest A l) := ⟨fun ⟨b, hb⟩ => by cases b <;> simp_all⟩
    letI : Unique (G.Rest A l → S) := Pi.uniqueOfIsEmpty _
    rw [specEntropy_mul_conjTranspose]
    exact specEntropy_unique _ (by rw [Matrix.trace_mul_comm]; exact hc)
  · -- end `false` held, end `true` not
    rw [if_pos (by tauto)]
    letI : Unique (G.Held A l) :=
      { default := ⟨false, h0⟩, uniq := fun ⟨b, hb⟩ => by cases b; rfl; exact absurd hb h1 }
    letI : Unique (G.Rest A l) :=
      { default := ⟨true, h1⟩, uniq := fun ⟨b, hb⟩ => by cases b; exact absurd h0 hb; rfl }
    have hcut : G.linkCut A ψ l =
        ψ.submatrix (Equiv.funUnique (G.Held A l) S) (Equiv.funUnique (G.Rest A l) S) := by
      ext u w
      simp only [linkCut, join, Matrix.of_apply, Matrix.submatrix_apply, Equiv.funUnique_apply,
        dif_pos h0, dif_neg h1]
      rfl
    rw [hcut, specEntropy_submatrix]
    rfl
  · -- end `true` held, end `false` not
    rw [if_pos (by tauto)]
    letI : Unique (G.Held A l) :=
      { default := ⟨true, h1⟩, uniq := fun ⟨b, hb⟩ => by cases b; exact absurd hb h0; rfl }
    letI : Unique (G.Rest A l) :=
      { default := ⟨false, h0⟩, uniq := fun ⟨b, hb⟩ => by cases b; rfl; exact absurd h1 hb }
    have hcut : G.linkCut A ψ l =
        ψᵀ.submatrix (Equiv.funUnique (G.Held A l) S) (Equiv.funUnique (G.Rest A l) S) := by
      ext u w
      simp only [linkCut, join, Matrix.of_apply, Matrix.submatrix_apply, Equiv.funUnique_apply,
        dif_pos h1, dif_neg h0, Matrix.transpose_apply]
      rfl
    rw [hcut, specEntropy_submatrix, specEntropy_mul_conjTranspose]
    have ht : (ψᵀ)ᴴ * ψᵀ = (ψ * ψᴴ)ᵀ := by
      have hct : (ψᵀ)ᴴ = (ψᴴ)ᵀ := by ext i j; simp
      rw [Matrix.transpose_mul, hct]
    rw [specEntropy_congr _ ((isHermitian_mul_conjTranspose_self ψ).transpose) ht]
    exact specEntropy_transpose _ _
  · -- neither end held
    rw [if_neg (not_not.mpr (iff_of_false h0 h1))]
    haveI : IsEmpty (G.Held A l) := ⟨fun ⟨b, hb⟩ => by cases b <;> simp_all⟩
    letI : Unique (G.Held A l → S) := Pi.uniqueOfIsEmpty _
    exact specEntropy_unique _ hc

/-- **THEOREM** (the entropy of a cut of the exchange). The entropy of the region's reduced state
is the sum, over the links its boundary cuts, of each link's entanglement entropy. -/
theorem cut_entropy (ψ : L → Matrix S S ℂ) (hψ : ∀ l, IsPureState (ψ l)) :
    vonNeumannEntropy (G.reduced A ψ hψ) = ∑ l ∈ G.cutLinks A, linkEntropy (ψ l) := by
  have hρ : G.reduced A ψ hψ =
      piKronDensity fun l => reducedLeft (G.linkCut A (ψ l) l) (G.linkCut_pure A (hψ l) l) :=
    DensityMatrix.ext (G.cutCoeff_mul_conjTranspose A ψ)
  rw [hρ, entropy_piKron, cutLinks, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact G.linkCut_entropy A (hψ l) l

/-- **THEOREM** (uniform links). If every link has entanglement entropy `E`, the region's entropy
is `E` times the number of links its boundary cuts. -/
theorem cut_entropy_uniform (ψ : L → Matrix S S ℂ) (hψ : ∀ l, IsPureState (ψ l)) {E : ℝ}
    (hE : ∀ l, linkEntropy (ψ l) = E) :
    vonNeumannEntropy (G.reduced A ψ hψ) = E * (G.cutLinks A).card := by
  rw [G.cut_entropy A ψ hψ, Finset.sum_congr rfl fun l _ => hE l, Finset.sum_const, nsmul_eq_mul,
    mul_comm]

/-- The area of the boundary of `A`: the number of exchange links through it times the area per
link `a` (section R's definition). -/
def area (a : ℝ) : ℝ := a * (G.cutLinks A).card

/-- **THEOREM** (the area law of the exchange). With every link of entanglement `E` and area per
link `a > 0`, `S(ρ_A) = η · area(∂A)` with `η = E / a`. Assumed: the link state (pure pairs) and
its uniformity. Not assumed: an area law, a registration, `NoInterior`. -/
theorem area_law (ψ : L → Matrix S S ℂ) (hψ : ∀ l, IsPureState (ψ l)) {E a : ℝ}
    (hE : ∀ l, linkEntropy (ψ l) = E) (ha : 0 < a) :
    vonNeumannEntropy (G.reduced A ψ hψ) = E / a * G.area A a := by
  rw [G.cut_entropy_uniform A ψ hψ hE, area]
  field_simp

end ExchangeGraph

/-! ### Maximally entangled links -/

section MaxEnt

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The maximally entangled pair on `S × S`: `ψ = |S|^{−1/2} · 1`. -/
def maxEntLink (S : Type*) [Fintype S] [DecidableEq S] : Matrix S S ℂ :=
  (((Real.sqrt (Fintype.card S))⁻¹ : ℝ) : ℂ) • (1 : Matrix S S ℂ)

theorem maxEntLink_mul :
    maxEntLink S * (maxEntLink S)ᴴ =
      Matrix.diagonal fun _ => ((1 / (Fintype.card S : ℝ) : ℝ) : ℂ) := by
  have hc : ((Real.sqrt (Fintype.card S))⁻¹ : ℝ) * (Real.sqrt (Fintype.card S))⁻¹ =
      1 / (Fintype.card S : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]
  ext i j
  by_cases h : i = j
  · subst h
    simp [maxEntLink, Matrix.mul_apply, Matrix.one_apply, ← hc]
  · simp [maxEntLink, Matrix.mul_apply, Matrix.one_apply, h, Matrix.diagonal_apply_ne _ h]

theorem maxEntLink_pure [Nonempty S] : IsPureState (maxEntLink S) := by
  unfold IsPureState
  rw [maxEntLink_mul, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  rw [mul_one_div_cancel hn, Complex.ofReal_one]

/-- **THEOREM**. A maximally entangled link has entanglement entropy `ln |S|`. -/
theorem linkEntropy_maxEnt [Nonempty S] : linkEntropy (maxEntLink S) = Real.log (Fintype.card S) := by
  have hD : (Matrix.diagonal fun _ : S => ((1 / (Fintype.card S : ℝ) : ℝ) : ℂ)).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro _; exact Complex.conj_ofReal _
  rw [linkEntropy, specEntropy_congr _ hD maxEntLink_mul,
    specEntropy_diagonal (fun _ => 1 / (Fintype.card S : ℝ)) hD, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.negMulLog, one_div, Real.log_inv]
  field_simp

end MaxEnt

/-- **THEOREM** (maximally entangled links). If every link is maximally entangled, the region's
entropy is (links cut) × `ln |S|`. -/
theorem ExchangeGraph.cut_entropy_maxEnt {V L S : Type*} [DecidableEq V] [Fintype L]
    [DecidableEq L] [Fintype S] [DecidableEq S] [Nonempty S] (G : ExchangeGraph V L)
    (A : Finset V) :
    vonNeumannEntropy (G.reduced A (fun _ => maxEntLink S) fun _ => maxEntLink_pure) =
      (G.cutLinks A).card * Real.log (Fintype.card S) := by
  rw [G.cut_entropy_uniform A _ _ fun _ => linkEntropy_maxEnt, mul_comm]

end

end Unification.RegistrationCore.CutEntropy
