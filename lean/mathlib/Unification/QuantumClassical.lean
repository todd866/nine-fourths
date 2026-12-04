import Whole.BlockMul
import Whole.CutsVsWhole
import Whole.SeparatingTest
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quantum vs Classical Laws: Border Rank, Cut Size, and the Triangle Dichotomy

Formalization of Assignment A (`QuantumClassical.lean`) for the unification library, building on
`Whole.CutsVsWhole`, `Whole.SeparatingTest`, and `Whole.BlockMul`:

* For a real bilinear/trilinear law `μ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ)`, `cutSize μ` is
  the maximum of its three flattening ranks (`Whole.flattening₁`, `Whole.flattening₂`,
  `Whole.flattening₃`).
* `PartByPart μ` holds iff the real border rank of `μ` is at most `cutSize μ` (i.e., `μ` is an
  entrywise limit of bilinear laws factoring through pointwise multiplication of dimension
  `cutSize μ`), and `CarriesWhole μ := ¬ PartByPart μ`.
* **Hinge bridge `(H1)`**: For a law `μ` on three legs indexed by the same `ι`, a nonzero
  `Whole.separatingTest` gives border rank above `|ι|`, which bounds every cut rank.
  Thus `CarriesWhole μ` (`carriesWhole_of_separatingTest`, `carriesWhole_of_hypothesis`).
* **`(A4)`**: The unclocked triangle law `matMulLaw n` (`T_n`, `n × n` matrix multiplication)
  has cut size `n²`, carries a nonzero separating-test witness, and satisfies `CarriesWhole`
  (`¬ PartByPart`) for every `n ≥ 2`.
* **`(A5)`**: Every single-part law `singlePartLaw w` — in particular the diagonal law
  `Whole.diagLaw (Fin c) ℝ` (`D_c`) — and every law factoring through single-part coordinates
  after fixing a central clock (`ClockedSinglePartLaw`) is `PartByPart`.
* **`(A6)`**: Dichotomy theorem for the 2-parameter family of clock-shift-equivariant pair-data
  laws `pairDataLaw n α β = α • T_n + β • diagEntryLaw n` (`n ≥ 2`):
  `CarriesWhole (pairDataLaw n α β) ↔ α ≠ 0` — i.e., `CarriesWhole` iff its closed-triangle
  content `α` is nonzero (and equivalently iff `HasNonzeroSeparatingTest`). We also prove the
  rank-1 triangle-factorisation counterexample (`triangle_rankOne_factorises` and
  `rankOneLaw_partByPart`): on rank-1 ("pure timestamp difference") pair data, the
  closed-triangle trace collapses to a rank-1 product and any rank-1 bilinear law is `PartByPart`.
-/

namespace Unification.QuantumClassical

open Matrix Filter LinearMap Module
open scoped Topology BigOperators

section Helpers

/-- Flatten an `n × n` matrix to a vector on `Fin n × Fin n → ℝ`. -/
def matToVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n × Fin n → ℝ :=
  fun p => A p.1 p.2

/-- Unflatten a vector on `Fin n × Fin n → ℝ` to an `n × n` matrix. -/
def vecToMat {n : ℕ} (x : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x (i, j)

@[simp] theorem matToVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    matToVec A (a, b) = A a b := rfl

@[simp] theorem vecToMat_apply {n : ℕ} (x : Fin n × Fin n → ℝ) (a b : Fin n) :
    vecToMat x a b = x (a, b) := rfl

@[simp] theorem matToVec_vecToMat {n : ℕ} (x : Fin n × Fin n → ℝ) :
    matToVec (vecToMat x) = x := rfl

@[simp] theorem vecToMat_matToVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    vecToMat (matToVec A) = A := rfl

@[simp] theorem matToVec_zero {n : ℕ} : matToVec (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := rfl

/-- Entrywise formula for `U * diagonal d * V`. -/
theorem mul_diagonal_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    (U : Matrix α β ℝ) (d : β → ℝ) (V : Matrix β γ ℝ) (a : α) (b : γ) :
    (U * diagonal d * V) a b = ∑ t : β, U a t * d t * V t b := by
  simp [Matrix.mul_apply, Matrix.diagonal]

/-- Reindexing a finite sum along an injection when the summand vanishes outside its image. -/
theorem sum_eq_sum_comp_of_zero_outside {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (f : β → ℝ) (hf : ∀ y, (∀ x, e x ≠ y) → f y = 0) :
    ∑ y : β, f y = ∑ x : α, f (e x) := by
  rw [← Finset.sum_image (f := f) (g := e) (fun x₁ _ x₂ _ h => e.injective h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)
  apply hf y
  intro x hx
  exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)

end Helpers

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real bilinear law on `ι → ℝ` (equivalently a trilinear law via `trilinearForm`). -/
abbrev BilinearLaw (ι : Type*) := (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ)

/-- Trilinear form associated to a bilinear law `μ` via the standard inner product. -/
def trilinearForm (μ : BilinearLaw ι) (x y z : ι → ℝ) : ℝ :=
  dotProduct z (μ x y)

/-- Slice matrix of a bilinear law `μ` at first input `x`: the matrix of `y ↦ μ x y` in the
standard basis of `ι → ℝ`. -/
def sliceMat (μ : BilinearLaw ι) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => μ x (Pi.single b 1) a

theorem sliceMat_mulVec (μ : BilinearLaw ι) (x y : ι → ℝ) :
    (sliceMat μ x).mulVec y = μ x y := by
  ext a
  have hy : y = ∑ b : ι, y b • Pi.single b (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp [sliceMat, Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, mul_comm]

theorem sliceMat_eq_of_mulVec_eq {μ : BilinearLaw ι} {x : ι → ℝ} {M : Matrix ι ι ℝ}
    (h : ∀ y, M.mulVec y = μ x y) :
    sliceMat μ x = M := by
  ext a b
  have hb := congrFun (h (Pi.single b 1)) a
  simpa [sliceMat, Matrix.mulVec, dotProduct, Pi.single_apply] using hb.symm

/-- First-mode flattening rank of `μ` (using `Whole.flattening₁`). -/
noncomputable def cutSize₁ (μ : BilinearLaw ι) : ℕ :=
  Module.finrank ℝ (LinearMap.range (Whole.flattening₁ μ))

/-- Second-mode flattening rank of `μ` (using `Whole.flattening₂`). -/
noncomputable def cutSize₂ (μ : BilinearLaw ι) : ℕ :=
  Module.finrank ℝ (LinearMap.range (Whole.flattening₂ μ))

/-- Third-mode (dual) flattening rank of `μ` (using `Whole.flattening₃`). -/
noncomputable def cutSize₃ (μ : BilinearLaw ι) : ℕ :=
  Module.finrank ℝ (LinearMap.range (Whole.flattening₃ μ))

/-- Cut size of a bilinear law `μ`: the maximum of its three flattening ranks. -/
noncomputable def cutSize (μ : BilinearLaw ι) : ℕ :=
  max (cutSize₁ μ) (max (cutSize₂ μ) (cutSize₃ μ))

omit [Fintype ι] [DecidableEq ι] in
theorem cutSize₁_le_cutSize (μ : BilinearLaw ι) : cutSize₁ μ ≤ cutSize μ :=
  le_max_left _ _

omit [DecidableEq ι] in
theorem cutSize₁_le_card (μ : BilinearLaw ι) : cutSize₁ μ ≤ Fintype.card ι := by
  calc
    cutSize₁ μ ≤ Module.finrank ℝ (ι → ℝ) := LinearMap.finrank_range_le _
    _ = Fintype.card ι := by simp

omit [DecidableEq ι] in
theorem cutSize₂_le_card (μ : BilinearLaw ι) : cutSize₂ μ ≤ Fintype.card ι := by
  calc
    cutSize₂ μ ≤ Module.finrank ℝ (ι → ℝ) := LinearMap.finrank_range_le _
    _ = Fintype.card ι := by simp

omit [DecidableEq ι] in
theorem cutSize₃_le_card (μ : BilinearLaw ι) : cutSize₃ μ ≤ Fintype.card ι := by
  calc
    cutSize₃ μ ≤ Module.finrank ℝ (Module.Dual ℝ (ι → ℝ)) := LinearMap.finrank_range_le _
    _ = Module.finrank ℝ (ι → ℝ) := Subspace.dual_finrank_eq
    _ = Fintype.card ι := by simp

omit [DecidableEq ι] in
theorem cutSize_le_card (μ : BilinearLaw ι) : cutSize μ ≤ Fintype.card ι := by
  unfold cutSize
  exact max_le (cutSize₁_le_card μ) (max_le (cutSize₂_le_card μ) (cutSize₃_le_card μ))

omit [DecidableEq ι] in
theorem cutSize_unital (μ : BilinearLaw ι) (e : ι → ℝ)
    (hl : ∀ x, μ e x = x) (hr : ∀ x, μ x e = x) :
    cutSize μ = Fintype.card ι := by
  have h := Whole.unital_flattening_ranks μ e hl hr
  have hdim : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by simp
  have h1 : cutSize₁ μ = Fintype.card ι := by simpa [cutSize₁, hdim] using h.1
  have h2 : cutSize₂ μ = Fintype.card ι := by simpa [cutSize₂, hdim] using h.2.1
  have h3 : cutSize₃ μ = Fintype.card ι := by simpa [cutSize₃, hdim] using h.2.2.1
  simp [cutSize, h1, h2, h3]

/-- Exact tensor rank ≤ `r`: `μ` factors through `r`-dimensional pointwise multiplication,
equivalently every slice matrix factors simultaneously as `R * diagonal (P *ᵥ x) * Q`. -/
def HasExactRankLe (μ : BilinearLaw ι) (r : ℕ) : Prop :=
  ∃ (P Q : Matrix (Fin r) ι ℝ) (R : Matrix ι (Fin r) ℝ),
    ∀ x : ι → ℝ, sliceMat μ x = R * diagonal (P.mulVec x) * Q

/-- Border rank ≤ `r` over `ℝ`: `μ` is an entrywise limit of laws of exact tensor rank ≤ `r`. -/
def HasBorderRankLe (μ : BilinearLaw ι) (r : ℕ) : Prop :=
  ∃ (P Q : ℕ → Matrix (Fin r) ι ℝ) (R : ℕ → Matrix ι (Fin r) ℝ),
    ∀ (x : ι → ℝ) (a b : ι),
      Tendsto (fun k => (R k * diagonal ((P k).mulVec x) * Q k) a b)
        atTop (𝓝 (sliceMat μ x a b))

/-- A bilinear/trilinear law is `PartByPart` iff its real border rank is at most its cut size. -/
def PartByPart (μ : BilinearLaw ι) : Prop :=
  HasBorderRankLe μ (cutSize μ)

/-- A bilinear/trilinear law `CarriesWhole` iff it is not `PartByPart` (its border rank strictly
exceeds its cut size). -/
def CarriesWhole (μ : BilinearLaw ι) : Prop :=
  ¬ PartByPart μ

/-- A bilinear law has a nonzero separating-test witness if `Whole.separatingTest` is nonzero
on some triple of its slices `(sliceMat μ x₀, sliceMat μ x₁, sliceMat μ x₂)`. -/
def HasNonzeroSeparatingTest (μ : BilinearLaw ι) : Prop :=
  ∃ x₀ x₁ x₂ : ι → ℝ,
    Whole.separatingTest (sliceMat μ x₀) (sliceMat μ x₁) (sliceMat μ x₂) ≠ 0

theorem hasBorderRankLe_of_exact {μ : BilinearLaw ι} {r : ℕ} (h : HasExactRankLe μ r) :
    HasBorderRankLe μ r := by
  rcases h with ⟨P, Q, R, hR⟩
  refine ⟨fun _ => P, fun _ => Q, fun _ => R, fun x a b => ?_⟩
  have hconst : (fun _ : ℕ => (R * diagonal (P.mulVec x) * Q) a b) =
      fun _ : ℕ => sliceMat μ x a b := by
    funext _
    rw [hR x]
  simpa only [hconst] using (tendsto_const_nhds (x := sliceMat μ x a b))

/-- Border rank is monotone in the rank bound `r` (zero-padding into extra diagonal slots). -/
theorem hasBorderRankLe_mono {μ : BilinearLaw ι} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : HasBorderRankLe μ r₁) : HasBorderRankLe μ r₂ := by
  rcases h with ⟨P, Q, R, hlim⟩
  let e : Fin r₁ ↪ Fin r₂ := Fin.castLEEmb hr
  let P' : ℕ → Matrix (Fin r₂) ι ℝ := fun k =>
    Matrix.of fun t j => if ht : t.val < r₁ then P k ⟨t.val, ht⟩ j else 0
  let Q' : ℕ → Matrix (Fin r₂) ι ℝ := fun k =>
    Matrix.of fun t j => if ht : t.val < r₁ then Q k ⟨t.val, ht⟩ j else 0
  let R' : ℕ → Matrix ι (Fin r₂) ℝ := fun k =>
    Matrix.of fun i t => if ht : t.val < r₁ then R k i ⟨t.val, ht⟩ else 0
  refine ⟨P', Q', R', fun x a b => ?_⟩
  have heq : ∀ k, (R' k * diagonal ((P' k).mulVec x) * Q' k) a b =
      (R k * diagonal ((P k).mulVec x) * Q k) a b := by
    intro k
    rw [mul_diagonal_mul_apply, mul_diagonal_mul_apply]
    rw [sum_eq_sum_comp_of_zero_outside e]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hlt : (e t).val < r₁ := t.isLt
      have hfin : (⟨(e t).val, hlt⟩ : Fin r₁) = t := Fin.ext rfl
      have hR : R' k a (e t) = R k a t := by simp [R', hlt, hfin]
      have hQ : Q' k (e t) b = Q k t b := by simp [Q', hlt, hfin]
      have hP : (P' k).mulVec x (e t) = (P k).mulVec x t := by
        simp [P', Matrix.mulVec, dotProduct, hlt, hfin]
      rw [hR, hP, hQ]
    · intro y hy
      have hnot : ¬ y.val < r₁ := fun hlt => hy ⟨y.val, hlt⟩ (Fin.ext rfl)
      simp [R', hnot]
  simpa only [heq] using hlim x a b

theorem partByPart_of_exactRank_le_cutSize {μ : BilinearLaw ι} {r : ℕ}
    (h : HasExactRankLe μ r) (hr : r ≤ cutSize μ) :
    PartByPart μ :=
  hasBorderRankLe_mono hr (hasBorderRankLe_of_exact h)

end Definitions

section SeparatingTestBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any real bilinear law with border rank ≤ `r ≤ |ι|` has vanishing `Whole.separatingTest`
on every triple of slices (by zero-padding into `Matrix ι ι ℝ` and applying
`Whole.separatingTest_limit_real`). -/
theorem separatingTest_eq_zero_of_hasBorderRankLe {μ : BilinearLaw ι} {r : ℕ}
    (hr : r ≤ Fintype.card ι) (hbr : HasBorderRankLe μ r) (x₀ x₁ x₂ : ι → ℝ) :
    Whole.separatingTest (sliceMat μ x₀) (sliceMat μ x₁) (sliceMat μ x₂) = 0 := by
  classical
  rcases hbr with ⟨P, Q, R, hlim⟩
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin r ↪ ι := (Fin.castLEEmb hr).trans eqv.toEmbedding
  let U : ℕ → Matrix ι ι ℝ := fun k =>
    Matrix.of fun a j => if hj : ∃ t : Fin r, e t = j then R k a hj.choose else 0
  let V : ℕ → Matrix ι ι ℝ := fun k =>
    Matrix.of fun j b => if hj : ∃ t : Fin r, e t = j then Q k hj.choose b else 0
  let xs : Fin 3 → (ι → ℝ) := ![x₀, x₁, x₂]
  let d : ℕ → Fin 3 → ι → ℝ := fun k i j =>
    if hj : ∃ t : Fin r, e t = j then (P k).mulVec (xs i) hj.choose else 0
  let Mseq : ℕ → Fin 3 → Matrix ι ι ℝ := fun k i => U k * diagonal (d k i) * V k
  let M : Fin 3 → Matrix ι ι ℝ := fun i => sliceMat μ (xs i)
  have hpad : ∀ k i a b, Mseq k i a b = (R k * diagonal ((P k).mulVec (xs i)) * Q k) a b := by
    intro k i a b
    dsimp only [Mseq]
    rw [mul_diagonal_mul_apply, mul_diagonal_mul_apply]
    rw [sum_eq_sum_comp_of_zero_outside e]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hex : ∃ t' : Fin r, e t' = e t := ⟨t, rfl⟩
      have hU : U k a (e t) = R k a t := by
        dsimp only [U, Matrix.of_apply]
        simp only [hex, ↓reduceDIte]
        exact congrArg (R k a) (e.injective hex.choose_spec)
      have hd : d k i (e t) = (P k).mulVec (xs i) t := by
        dsimp only [d]
        simp only [hex, ↓reduceDIte]
        exact congrArg ((P k).mulVec (xs i)) (e.injective hex.choose_spec)
      have hV : V k (e t) b = Q k t b := by
        dsimp only [V, Matrix.of_apply]
        simp only [hex, ↓reduceDIte]
        exact congrArg (fun s => Q k s b) (e.injective hex.choose_spec)
      rw [hU, hd, hV]
    · intro y hy
      have hno : ¬ ∃ t : Fin r, e t = y := fun ⟨t, ht⟩ => hy t ht
      simp [U, hno]
  have hlim' : ∀ i a b, Tendsto (fun k => Mseq k i a b) atTop (𝓝 (M i a b)) := by
    intro i a b
    simpa only [hpad] using hlim (xs i) a b
  have h0 := Whole.separatingTest_limit_real U V d Mseq M (fun _ _ => rfl) hlim'
  simpa [M, xs] using h0

/-- Every `PartByPart` law has identically vanishing `Whole.separatingTest` on all slice triples. -/
theorem separatingTest_eq_zero_of_partByPart {μ : BilinearLaw ι} (h : PartByPart μ)
    (x₀ x₁ x₂ : ι → ℝ) :
    Whole.separatingTest (sliceMat μ x₀) (sliceMat μ x₁) (sliceMat μ x₂) = 0 :=
  separatingTest_eq_zero_of_hasBorderRankLe (cutSize_le_card μ) h x₀ x₁ x₂

/-- For a law with all three legs indexed by `ι`, a nonzero separating test gives border rank
above `Fintype.card ι`, hence above the largest cut rank. -/
theorem carriesWhole_of_separatingTest {μ : BilinearLaw ι} (hS : HasNonzeroSeparatingTest μ) :
    CarriesWhole μ := by
  intro hpart
  rcases hS with ⟨x₀, x₁, x₂, hne⟩
  exact hne (separatingTest_eq_zero_of_partByPart hpart x₀ x₁ x₂)

/-- Hinge `(H1)` input hypothesis: a physical system whose interaction law carries nonzero
separating-test content (`S ≠ 0`). -/
structure WholeLawHypothesis (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The system's bilinear interaction law on `ι → ℝ`. -/
  law : BilinearLaw ι
  /-- Hinge (H1): the separating test `M₁ adj(M₀) M₂ - M₂ adj(M₀) M₁` does not vanish
  identically on slices of `law`. -/
  separatingTest_ne_zero : HasNonzeroSeparatingTest law

/-- A law satisfying Hinge `(H1)` with all three legs indexed by `ι` carries a whole
(`CarriesWhole`). -/
theorem carriesWhole_of_hypothesis (H : WholeLawHypothesis ι) :
    CarriesWhole H.law :=
  carriesWhole_of_separatingTest H.separatingTest_ne_zero

end SeparatingTestBridge

section UnclockedTriangleLaw

/-- The unclocked triangle law `T_n` (`n × n` matrix multiplication) viewed as a real bilinear
law on `Fin n × Fin n → ℝ`. -/
def matMulLaw (n : ℕ) : BilinearLaw (Fin n × Fin n) where
  toFun x :=
    { toFun := fun y p => ∑ k : Fin n, x (p.1, k) * y (k, p.2)
      map_add' := fun y₁ y₂ => by
        ext ⟨a, b⟩
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext ⟨a, b⟩
        simp [Finset.mul_sum, mul_left_comm] }
  map_add' x₁ x₂ := by
    refine LinearMap.ext fun y => funext fun ⟨a, b⟩ => ?_
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    refine LinearMap.ext fun y => funext fun ⟨a, b⟩ => ?_
    simp [Finset.mul_sum, mul_assoc]

theorem matMulLaw_matToVec (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    matMulLaw n (matToVec A) (matToVec B) = matToVec (A * B) := by
  ext ⟨a, b⟩
  simp [matMulLaw, matToVec, Matrix.mul_apply]

theorem sliceMat_matMulLaw (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    sliceMat (matMulLaw n) (matToVec A) = Whole.leftMulMatrix A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Whole.leftMulMatrix_apply]
  simp only [sliceMat, Matrix.of_apply, matMulLaw, LinearMap.coe_mk, AddHom.coe_mk, matToVec]
  by_cases hbd : b = d
  · subst hbd
    have hsum : ∑ k : Fin n, A a k * (Pi.single (c, b) (1 : ℝ) : Fin n × Fin n → ℝ) (k, b) =
        A a c := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc
        have hne : (k, b) ≠ (c, b) := fun h => hkc (congrArg Prod.fst h)
        simp [Pi.single_eq_of_ne hne]
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    simpa using hsum
  · simp only [hbd, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (k, b) ≠ (c, d) := fun h => hbd (congrArg Prod.snd h)
    simp [Pi.single_eq_of_ne hne]

/-- The unclocked triangle law `T_n` has cut size `n * n` (all three flattening ranks equal `n²`,
matching `Whole.matrix_mul_flattening_ranks`). -/
theorem matMulLaw_cutSize (n : ℕ) : cutSize (matMulLaw n) = n * n := by
  have h := cutSize_unital (matMulLaw n) (matToVec (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun x => by
      rw [← matToVec_vecToMat x, matMulLaw_matToVec, one_mul])
    (fun x => by
      rw [← matToVec_vecToMat x, matMulLaw_matToVec, mul_one])
  simpa [Fintype.card_prod, Fintype.card_fin] using h

/-- For every `n ≥ 2`, the unclocked triangle law `T_n` has a nonzero separating-test witness
`(L I, L E_{01}, L E_{10})`, generalizing `Whole.separatingTest_witness_ne_zero` from `n = 2`
to all `n ≥ 2`. -/
theorem matMulLaw_separatingTest_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    HasNonzeroSeparatingTest (matMulLaw n) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  refine ⟨matToVec (1 : Matrix (Fin n) (Fin n) ℝ),
    matToVec (Matrix.single i₀ i₁ (1 : ℝ)),
    matToVec (Matrix.single i₁ i₀ (1 : ℝ)), ?_⟩
  rw [sliceMat_matMulLaw, sliceMat_matMulLaw, sliceMat_matMulLaw]
  have heq : Whole.separatingTest
      (Whole.leftMulMatrix (1 : Matrix (Fin n) (Fin n) ℝ))
      (Whole.leftMulMatrix (Matrix.single i₀ i₁ (1 : ℝ)))
      (Whole.leftMulMatrix (Matrix.single i₁ i₀ (1 : ℝ))) =
      Whole.leftMulMatrix (Matrix.single i₀ i₀ (1 : ℝ) - Matrix.single i₁ i₁ (1 : ℝ)) := by
    unfold Whole.separatingTest
    rw [Whole.leftMulMatrix_one, Matrix.adjugate_one, mul_one, mul_one,
      ← Whole.leftMulMatrix_mul, ← Whole.leftMulMatrix_mul, ← Whole.leftMulMatrix_sub]
    simp [Matrix.single_mul_single_same]
  intro hzero
  rw [heq] at hzero
  have hentry := congrFun (congrFun hzero (i₀, i₀)) (i₀, i₀)
  rw [Whole.leftMulMatrix_apply] at hentry
  simp [Matrix.single, h01.symm] at hentry

/-- **(A4)** For every `n ≥ 2`, the unclocked triangle law `T_n` (`n × n` matrix multiplication)
is NOT `PartByPart` (its border rank strictly exceeds its cut size `n²`). -/
theorem matMulLaw_not_partByPart {n : ℕ} (hn : 2 ≤ n) :
    ¬ PartByPart (matMulLaw n) :=
  carriesWhole_of_separatingTest (matMulLaw_separatingTest_ne_zero hn)

/-- **(A4, positive phrasing)** For every `n ≥ 2`, the unclocked triangle law `T_n` carries a
whole (`CarriesWhole`). -/
theorem matMulLaw_carriesWhole {n : ℕ} (hn : 2 ≤ n) :
    CarriesWhole (matMulLaw n) :=
  matMulLaw_not_partByPart hn

/-- Exact-rank companion to `(A4)`: for `n ≥ 2`, `T_n` has no exact rank-`n²` factorization. -/
theorem matMulLaw_not_exactRank_cutSize {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasExactRankLe (matMulLaw n) (n * n) := by
  intro h
  have hpart : PartByPart (matMulLaw n) := by
    rw [PartByPart, matMulLaw_cutSize]
    exact hasBorderRankLe_of_exact h
  exact matMulLaw_not_partByPart hn hpart

end UnclockedTriangleLaw

section SinglePartAndClockedLaws

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-part (pointwise weighted) bilinear law `(x, y) ↦ (i ↦ w i * x i * y i)`:
each part evolves independently using only its own single-part coordinates. -/
def singlePartLaw (w : ι → ℝ) : BilinearLaw ι where
  toFun x :=
    { toFun := fun y i => w i * x i * y i
      map_add' := fun y₁ y₂ => by
        ext i
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c y => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' x₁ x₂ := by
    refine LinearMap.ext fun y => funext fun i => ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    ring
  map_smul' c x := by
    refine LinearMap.ext fun y => funext fun i => ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

omit [Fintype ι] in
theorem sliceMat_singlePartLaw (w x : ι → ℝ) :
    sliceMat (singlePartLaw w) x = diagonal (fun i => w i * x i) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [sliceMat, singlePartLaw]
  · simp [sliceMat, singlePartLaw, Matrix.diagonal, hab]

/-- Every single-part bilinear law (with arbitrary weights `w : ι → ℝ`, possibly zero on some
parts) has exact tensor rank at most its cut size, hence is `PartByPart`. -/
theorem singlePartLaw_partByPart (w : ι → ℝ) : PartByPart (singlePartLaw w) := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i => w i ≠ 0)
  let r : ℕ := S.card
  let e : Fin r ≃ { i : ι // i ∈ S } := (Fintype.equivFinOfCardEq (by simp [r])).symm
  -- Step 1: exact rank ≤ r = S.card
  let P : Matrix (Fin r) ι ℝ := Matrix.of fun t j => if (e t).val = j then w j else 0
  let Q : Matrix (Fin r) ι ℝ := Matrix.of fun t j => if (e t).val = j then 1 else 0
  let R : Matrix ι (Fin r) ℝ := Matrix.of fun i t => if (e t).val = i then 1 else 0
  have hexact : HasExactRankLe (singlePartLaw w) r := by
    refine ⟨P, Q, R, fun x => ?_⟩
    ext a b
    rw [sliceMat_singlePartLaw, mul_diagonal_mul_apply]
    have hPmul : ∀ t : Fin r, P.mulVec x t = w (e t).val * x (e t).val := by
      intro t
      simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply]
      rw [Finset.sum_eq_single (e t).val]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      by_cases hwa : w a = 0
      · rw [hwa, zero_mul]
        symm
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : (e t).val = a
        · rw [hPmul t, ht, hwa]; simp
        · simp [R, ht]
      · have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hwa⟩
        let t₀ : Fin r := e.symm ⟨a, haS⟩
        have ht₀ : (e t₀).val = a := by simp [t₀]
        symm
        rw [Finset.sum_eq_single t₀]
        · rw [hPmul t₀]
          simp [R, Q, ht₀]
        · intro t _ hne
          have hvalne : (e t).val ≠ a := by
            intro heq
            apply hne
            apply e.injective
            exact Subtype.ext (heq.trans ht₀.symm)
          simp [R, hvalne]
        · intro hmem
          exact absurd (Finset.mem_univ t₀) hmem
    · simp only [Matrix.diagonal_apply_ne _ hab]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hta : (e t).val = a
      · have htb : (e t).val ≠ b := by rw [hta]; exact hab
        simp [Q, htb]
      · simp [R, hta]
  -- Step 2: r ≤ cutSize₁ (singlePartLaw w) ≤ cutSize (singlePartLaw w)
  let emb : (Fin r → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v i => if hi : i ∈ S then v (e.symm ⟨i, hi⟩) else 0
      map_add' := fun v₁ v₂ => by
        ext i
        by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := fun c v => by
        ext i
        by_cases hi : i ∈ S <;> simp [hi] }
  have hinj : Function.Injective ((Whole.flattening₁ (singlePartLaw w)).comp emb) := by
    intro v₁ v₂ h
    ext t
    have h1 := congrFun (congrArg (fun f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) => f (fun _ => 1)) h) (e t).val
    simp only [Whole.flattening₁, LinearMap.comp_apply, singlePartLaw, LinearMap.coe_mk,
      AddHom.coe_mk, mul_one, emb, (e t).property, ↓reduceDIte, Subtype.coe_eta,
      Equiv.symm_apply_apply] at h1
    have hwne : w (e t).val ≠ 0 := (Finset.mem_filter.mp (e t).property).2
    exact mul_left_cancel₀ hwne h1
  have hr_le : r ≤ cutSize (singlePartLaw w) := by
    have h1 : r = Module.finrank ℝ (LinearMap.range
        ((Whole.flattening₁ (singlePartLaw w)).comp emb)) := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
    have h2 : Module.finrank ℝ (LinearMap.range
        ((Whole.flattening₁ (singlePartLaw w)).comp emb)) ≤ cutSize₁ (singlePartLaw w) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    rw [h1]
    exact h2.trans (cutSize₁_le_cutSize _)
  exact partByPart_of_exactRank_le_cutSize hexact hr_le

/-- The diagonal law `D_c = Whole.diagLaw (Fin c) ℝ` has cut size `c`. -/
theorem diagLaw_cutSize (c : ℕ) : cutSize (Whole.diagLaw (Fin c) ℝ) = c := by
  have h := cutSize_unital (Whole.diagLaw (Fin c) ℝ) (fun _ => 1)
    (fun x => by ext i; simp [Whole.diagLaw])
    (fun x => by ext i; simp [Whole.diagLaw])
  simpa [Fintype.card_fin] using h

/-- **(A5, diagonal law)** For every `c : ℕ`, the diagonal law `D_c = Whole.diagLaw (Fin c) ℝ`
is `PartByPart` (border rank ≤ cut size `c`). -/
theorem diagLaw_partByPart (c : ℕ) : PartByPart (Whole.diagLaw (Fin c) ℝ) := by
  have heq : Whole.diagLaw (Fin c) ℝ = singlePartLaw (fun _ : Fin c => (1 : ℝ)) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => funext fun i => ?_
    simp [Whole.diagLaw, singlePartLaw]
  rw [heq]
  exact singlePartLaw_partByPart _

theorem diagLaw_not_carriesWhole (c : ℕ) : ¬ CarriesWhole (Whole.diagLaw (Fin c) ℝ) :=
  fun h => h (diagLaw_partByPart c)

/-- A bilinear law built from single-part data after a central clock is fixed.

Physical principle (Einstein 1905, *Zur Elektrodynamik bewegter Körper*, §1): once a physical
synchronising process establishes a central clock, each part's state is assigned well-defined
single-part coordinates (via invertible coordinate maps `coord₁, coord₂, coord₃`), and a local
single-part law acts pointwise on those coordinates. -/
structure ClockedSinglePartLaw (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Description of the physical synchronising process fixing the central clock
  (Einstein 1905, §1). -/
  syncCarrier : Type
  /-- Witness that the synchronising carrier is physically realised (Einstein 1905, §1). -/
  syncRealised : Nonempty syncCarrier
  /-- The physical bilinear law on `ι → ℝ`. -/
  law : BilinearLaw ι
  /-- Invertible coordinate change into clocked single-part coordinates for input 1. -/
  coord₁ : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)
  /-- Invertible coordinate change into clocked single-part coordinates for input 2. -/
  coord₂ : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)
  /-- Invertible coordinate change from clocked single-part outputs back to system coordinates. -/
  coord₃ : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)
  /-- Per-part coupling weights in the clocked single-part basis. -/
  weights : ι → ℝ
  /-- The law factors as a single-part pointwise law in the clocked coordinates. -/
  factors : ∀ x y : ι → ℝ, law x y = coord₃ (singlePartLaw weights (coord₁ x) (coord₂ y))

/-- **(A5, general clocked single-part law)** Any bilinear law that reduces to a function of
single-part data once a central clock fixes coordinates is `PartByPart`. -/
theorem ClockedSinglePartLaw.partByPart (L : ClockedSinglePartLaw ι) :
    PartByPart L.law := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i => L.weights i ≠ 0)
  let r : ℕ := S.card
  let e : Fin r ≃ { i : ι // i ∈ S } := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let M₁ : Matrix ι ι ℝ := LinearMap.toMatrix' L.coord₁.toLinearMap
  let M₂ : Matrix ι ι ℝ := LinearMap.toMatrix' L.coord₂.toLinearMap
  let M₃ : Matrix ι ι ℝ := LinearMap.toMatrix' L.coord₃.toLinearMap
  have hM₁ : ∀ x, M₁.mulVec x = L.coord₁ x := fun x => by
    simp [M₁, LinearMap.toMatrix'_mulVec]
  have hM₂ : ∀ y, M₂.mulVec y = L.coord₂ y := fun y => by
    simp [M₂, LinearMap.toMatrix'_mulVec]
  have hM₃ : ∀ z, M₃.mulVec z = L.coord₃ z := fun z => by
    simp [M₃, LinearMap.toMatrix'_mulVec]
  -- Exact rank ≤ r = S.card
  let P : Matrix (Fin r) ι ℝ := Matrix.of fun t j => L.weights (e t).val * M₁ (e t).val j
  let Q : Matrix (Fin r) ι ℝ := Matrix.of fun t j => M₂ (e t).val j
  let R : Matrix ι (Fin r) ℝ := Matrix.of fun i t => M₃ i (e t).val
  have hexact : HasExactRankLe L.law r := by
    refine ⟨P, Q, R, fun x => ?_⟩
    apply sliceMat_eq_of_mulVec_eq
    intro y
    rw [L.factors x y, ← hM₃]
    ext a
    simp only [Matrix.mulVec, dotProduct, mul_diagonal_mul_apply]
    have hPmul : ∀ t : Fin r, P.mulVec x t = L.weights (e t).val * L.coord₁ x (e t).val := by
      intro t
      rw [← hM₁ x]
      simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hQmul : ∀ t : Fin r, ∑ b : ι, Q t b * y b = L.coord₂ y (e t).val := by
      intro t
      rw [← hM₂ y]
      simp [Matrix.mulVec, dotProduct, Q]
    calc
      ∑ b : ι, (∑ t : Fin r, R a t * P.mulVec x t * Q t b) * y b
        = ∑ t : Fin r, R a t * P.mulVec x t * (∑ b : ι, Q t b * y b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ t : Fin r, M₃ a (e t).val * (L.weights (e t).val * L.coord₁ x (e t).val *
            L.coord₂ y (e t).val) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hPmul t, hQmul t]
          dsimp only [R, Matrix.of_apply]
          ring
      _ = ∑ i : ι, M₃ a i * singlePartLaw L.weights (L.coord₁ x) (L.coord₂ y) i := by
          symm
          let embE : Fin r ↪ ι := ⟨fun t => (e t).val, fun _ _ h => e.injective (Subtype.ext h)⟩
          rw [sum_eq_sum_comp_of_zero_outside embE]
          · refine Finset.sum_congr rfl fun t _ => ?_
            rfl
          · intro i hi
            have hw0 : L.weights i = 0 := by
              by_contra hne
              have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
              have hhit : embE (e.symm ⟨i, hiS⟩) = i := by
                change (e (e.symm ⟨i, hiS⟩)).val = i
                simp
              exact hi (e.symm ⟨i, hiS⟩) hhit
            simp [singlePartLaw, hw0]
  -- Lower bound r ≤ cutSize₁ L.law ≤ cutSize L.law
  let emb : (Fin r → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v => L.coord₁.symm (fun i => if hi : i ∈ S then v (e.symm ⟨i, hi⟩) else 0)
      map_add' := fun v₁ v₂ => by
        rw [← map_add]
        congr 1
        ext i
        by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := fun c v => by
        rw [← map_smul]
        congr 1
        ext i
        by_cases hi : i ∈ S <;> simp [hi] }
  have hinj : Function.Injective ((Whole.flattening₁ L.law).comp emb) := by
    intro v₁ v₂ h
    ext t
    have hy := congrArg (fun f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) =>
      L.coord₃.symm (f (L.coord₂.symm (fun _ => 1)))) h
    simp only [Whole.flattening₁, LinearMap.comp_apply, L.factors, emb, LinearMap.coe_mk,
      AddHom.coe_mk, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at hy
    have ht := congrFun hy (e t).val
    simp only [singlePartLaw, LinearMap.coe_mk, AddHom.coe_mk, mul_one,
      (e t).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at ht
    have hwne : L.weights (e t).val ≠ 0 := (Finset.mem_filter.mp (e t).property).2
    exact mul_left_cancel₀ hwne ht
  have hr_le : r ≤ cutSize L.law := by
    have h1 : r = Module.finrank ℝ (LinearMap.range ((Whole.flattening₁ L.law).comp emb)) := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
    have h2 : Module.finrank ℝ (LinearMap.range ((Whole.flattening₁ L.law).comp emb)) ≤
        cutSize₁ L.law :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    rw [h1]
    exact h2.trans (cutSize₁_le_cutSize _)
  exact partByPart_of_exactRank_le_cutSize hexact hr_le

theorem ClockedSinglePartLaw.not_carriesWhole (L : ClockedSinglePartLaw ι) :
    ¬ CarriesWhole L.law :=
  fun h => h L.partByPart

end SinglePartAndClockedLaws

section ShiftInvariantDichotomy

/-- Diagonal (length-1 loop / single-part) bilinear law on `n × n` pair data:
`diagEntryLaw n x y (a, b) = if a = b then x (a, a) * y (a, a) else 0`. -/
def diagEntryLaw (n : ℕ) : BilinearLaw (Fin n × Fin n) where
  toFun x :=
    { toFun := fun y p => if p.1 = p.2 then x (p.1, p.1) * y (p.1, p.1) else 0
      map_add' := fun y₁ y₂ => by
        ext ⟨a, b⟩
        dsimp only [Pi.add_apply]
        by_cases hab : a = b <;> simp [hab, mul_add]
      map_smul' := fun c y => by
        ext ⟨a, b⟩
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases hab : a = b <;> simp [hab, mul_left_comm] }
  map_add' x₁ x₂ := by
    refine LinearMap.ext fun y => funext fun ⟨a, b⟩ => ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    by_cases hab : a = b <;> simp [hab, add_mul]
  map_smul' c x := by
    refine LinearMap.ext fun y => funext fun ⟨a, b⟩ => ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    by_cases hab : a = b <;> simp [hab, mul_assoc]

/-- The 2-parameter family of clock-shift-equivariant bilinear laws built from pair data:
`pairDataLaw n α β = α • T_n + β • diagEntryLaw n`, combining closed-triangle content `α` with
single-part diagonal content `β`. -/
def pairDataLaw (n : ℕ) (α β : ℝ) : BilinearLaw (Fin n × Fin n) :=
  α • matMulLaw n + β • diagEntryLaw n

theorem pairDataLaw_one_zero (n : ℕ) : pairDataLaw n 1 0 = matMulLaw n := by
  simp [pairDataLaw]

theorem pairDataLaw_apply (n : ℕ) (α β : ℝ) (x y : Fin n × Fin n → ℝ) (a b : Fin n) :
    pairDataLaw n α β x y (a, b) =
      α * (∑ k : Fin n, x (a, k) * y (k, b)) +
      β * (if a = b then x (a, a) * y (a, a) else 0) := by
  simp [pairDataLaw, matMulLaw, diagEntryLaw]

/-- Clock-origin shift conjugation `X ↦ D X D⁻¹` on `Matrix (Fin n) (Fin n) ℝ` for `u : Fin n → ℝˣ`. -/
noncomputable def clockConj (n : ℕ) (u : Fin n → ℝˣ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => (u i : ℝ)) * X * diagonal (fun i => ((u i)⁻¹ : ℝ))

theorem clockConj_apply (n : ℕ) (u : Fin n → ℝˣ) (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    clockConj n u X a b = (u a : ℝ) * X a b * ((u b)⁻¹ : ℝ) := by
  simp [clockConj, Matrix.mul_apply, Matrix.diagonal]

theorem clockConj_diag (n : ℕ) (u : Fin n → ℝˣ) (X : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) :
    clockConj n u X a a = X a a := by
  rw [clockConj_apply]
  have hu : (u a : ℝ) ≠ 0 := Units.ne_zero _
  field_simp

/-- Every `pairDataLaw n α β` is equivariant under clock-origin shifts `X ↦ D X D⁻¹`. -/
theorem pairDataLaw_shiftEquivariant (n : ℕ) (α β : ℝ) (u : Fin n → ℝˣ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    pairDataLaw n α β (matToVec (clockConj n u X)) (matToVec (clockConj n u Y)) =
      matToVec (clockConj n u (vecToMat
        (pairDataLaw n α β (matToVec X) (matToVec Y)))) := by
  ext ⟨a, b⟩
  simp only [matToVec_apply, vecToMat_apply, pairDataLaw_apply, clockConj_apply]
  have hsum : ∑ k : Fin n, ((u a : ℝ) * X a k * ((u k)⁻¹ : ℝ)) *
      ((u k : ℝ) * Y k b * ((u b)⁻¹ : ℝ)) =
      (u a : ℝ) * (∑ k : Fin n, X a k * Y k b) * ((u b)⁻¹ : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have huk : (u k : ℝ) ≠ 0 := Units.ne_zero _
    field_simp
  rw [hsum]
  by_cases hab : a = b
  · subst hab
    have hua : (u a : ℝ) ≠ 0 := Units.ne_zero _
    have hcancel : ∀ z : ℝ, (u a : ℝ) * z * ((u a)⁻¹ : ℝ) = z := fun z => by
      rw [mul_comm (u a : ℝ) z, mul_assoc, mul_inv_cancel₀ hua, mul_one]
    simp only [↓reduceIte, hcancel]
  · simp only [hab, ↓reduceIte, mul_zero, add_zero]
    ring

/-- The trilinear form associated to `pairDataLaw n α β` is invariant under every clock-origin
shift `u : Fin n → ℝˣ` (reusing `Whole.triangle_diagonal` for the closed-triangle term). -/
theorem pairDataLaw_trilinear_shiftInvariant (n : ℕ) (α β : ℝ) (u : Fin n → ℝˣ)
    (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    trilinearForm (pairDataLaw n α β)
        (matToVec (clockConj n u X))
        (matToVec (clockConj n u Y))
        (matToVec (clockConj n u Z)ᵀ) =
      trilinearForm (pairDataLaw n α β)
        (matToVec X)
        (matToVec Y)
        (matToVec Zᵀ) := by
  have htr : ∀ A B C : Matrix (Fin n) (Fin n) ℝ,
      trilinearForm (pairDataLaw n α β)
        (matToVec A) (matToVec B) (matToVec Cᵀ) =
      α * Matrix.trace (A * B * C) + β * ∑ i : Fin n, A i i * B i i * C i i := by
    intro A B C
    unfold trilinearForm
    simp only [dotProduct, matToVec_apply, Matrix.transpose_apply,
      pairDataLaw_apply, Fintype.sum_prod_type]
    have hsplit : ∑ a : Fin n, ∑ b : Fin n, C b a *
        (α * (∑ k : Fin n, A a k * B k b) + β * (if a = b then A a a * B a a else 0)) =
        α * (∑ a : Fin n, ∑ b : Fin n, C b a * ∑ k : Fin n, A a k * B k b) +
        β * (∑ a : Fin n, ∑ b : Fin n, C b a * (if a = b then A a a * B a a else 0)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit]
    congr 1
    · congr 1
      rw [Matrix.trace_mul_cycle, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply]
      calc
        ∑ a : Fin n, ∑ b : Fin n, C b a * ∑ k : Fin n, A a k * B k b
          = ∑ b : Fin n, ∑ a : Fin n, C b a * ∑ k : Fin n, A a k * B k b := Finset.sum_comm
        _ = ∑ b : Fin n, ∑ a : Fin n, (∑ k : Fin n, C b a * A a k * B k b) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ b : Fin n, ∑ k : Fin n, (∑ a : Fin n, C b a * A a k) * B k b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro b _ hba
        simp [Ne.symm hba]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
  rw [htr, htr]
  have htri : Matrix.trace (clockConj n u X * clockConj n u Y * clockConj n u Z) =
      Matrix.trace (X * Y * Z) := by
    simpa [clockConj] using Whole.triangle_diagonal u X Y Z
  have hdiag : ∑ i : Fin n, clockConj n u X i i * clockConj n u Y i i * clockConj n u Z i i =
      ∑ i : Fin n, X i i * Y i i * Z i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clockConj_diag, clockConj_diag, clockConj_diag]
  rw [htri, hdiag]

/-- **(A6, zero triangle content → `PartByPart`)** When `α = 0`, `pairDataLaw n 0 β` is a pure
single-part diagonal law and is `PartByPart` for every `n : ℕ` and `β : ℝ`. -/
theorem pairDataLaw_zero_partByPart (n : ℕ) (β : ℝ) :
    PartByPart (pairDataLaw n 0 β) := by
  have heq : pairDataLaw n 0 β =
      singlePartLaw (fun p : Fin n × Fin n => if p.1 = p.2 then β else 0) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => funext fun ⟨a, b⟩ => ?_
    simp only [pairDataLaw_apply, zero_mul, zero_add, singlePartLaw, LinearMap.coe_mk,
      AddHom.coe_mk]
    by_cases hab : a = b
    · subst hab; simp [mul_assoc]
    · simp [hab]
  rw [heq]
  exact singlePartLaw_partByPart _

/-- **(A6, nonzero triangle content → `S ≠ 0`)** For every `n ≥ 2`, `α ≠ 0`, and EVERY `β : ℝ`,
`pairDataLaw n α β` has a nonzero separating-test witness `(P, E_{01}, E_{00})` where `P` is the
zero-diagonal cyclic permutation matrix on `Fin n`. -/
theorem pairDataLaw_separatingTest_ne_zero {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    HasNonzeroSeparatingTest (pairDataLaw n α β) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  -- Cyclic shift permutation `σ k = (k + 1) mod n` with no fixed points (`n ≥ 2`).
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun k => ⟨(k.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun k => by
        apply Fin.ext
        dsimp only
        have hk : k.val < n := k.isLt
        rw [Nat.mod_add_mod, show k.val + 1 + (n - 1) = k.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      right_inv := fun k => by
        apply Fin.ext
        dsimp only
        have hk : k.val < n := k.isLt
        rw [Nat.mod_add_mod, show k.val + (n - 1) + 1 = k.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk] }
  have hσ_ne : ∀ k : Fin n, σ k ≠ k := by
    intro k hk
    have hval : (k.val + 1) % n = k.val := congrArg Fin.val hk
    have hlt : k.val < n := k.isLt
    by_cases hlast : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hval
      omega
    · have hk' : k.val + 1 = n := by omega
      rw [hk', Nat.mod_self] at hval
      omega
  have hσ0 : σ i₀ = i₁ := by
    apply Fin.ext
    change (0 + 1) % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j = σ i then 1 else 0
  let Pinv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = σ j then 1 else 0
  have hPPinv : P * Pinv = 1 := by
    ext a b
    simp only [Matrix.mul_apply, P, Pinv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : σ a ≠ σ b := fun h => hab (σ.injective h)
        simp [hab, hne]
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hPdiag : ∀ i : Fin n, P i i = 0 := fun i => by
    simp [P, Ne.symm (hσ_ne i)]
  -- Slice helper: any zero-diagonal matrix `X` gives slice `α • leftMulMatrix X`.
  have hslice_zeroDiag : ∀ X : Matrix (Fin n) (Fin n) ℝ, (∀ i, X i i = 0) →
      sliceMat (pairDataLaw n α β) (matToVec X) = α • Whole.leftMulMatrix X := by
    intro X hXd
    apply sliceMat_eq_of_mulVec_eq
    intro y
    have hL : (Whole.leftMulMatrix X).mulVec y = matMulLaw n (matToVec X) y := by
      rw [← sliceMat_matMulLaw n X, sliceMat_mulVec]
    rw [Matrix.smul_mulVec, hL]
    ext ⟨a, b⟩
    simp only [Pi.smul_apply, smul_eq_mul, pairDataLaw_apply, matMulLaw, LinearMap.coe_mk,
      AddHom.coe_mk, matToVec_apply]
    by_cases hab : a = b
    · subst hab
      simp [hXd a]
    · simp [hab]
  let X₀ : Matrix (Fin n) (Fin n) ℝ := P
  let X₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.single i₀ i₁ (1 : ℝ)
  let X₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.single i₀ i₀ (1 : ℝ)
  refine ⟨matToVec X₀, matToVec X₁, matToVec X₂, ?_⟩
  set M₀ := sliceMat (pairDataLaw n α β) (matToVec X₀)
  set M₁ := sliceMat (pairDataLaw n α β) (matToVec X₁)
  set M₂ := sliceMat (pairDataLaw n α β) (matToVec X₂)
  have hM₀ : M₀ = α • Whole.leftMulMatrix P := hslice_zeroDiag P hPdiag
  have hM₁ : M₁ = α • Whole.leftMulMatrix X₁ := hslice_zeroDiag X₁ (fun i => by
    by_cases hi : i = i₀
    · subst hi; simp [X₁, Matrix.single, h01.symm]
    · simp [X₁, Matrix.single, Ne.symm hi])
  -- Invert `M₀` and express `adjugate M₀` explicitly via `Pinv`.
  have hM₀_inv : M₀ * (α⁻¹ • Whole.leftMulMatrix Pinv) = 1 := by
    rw [hM₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Whole.leftMulMatrix_mul, hPPinv,
      Whole.leftMulMatrix_one, mul_inv_cancel₀ hα, one_smul]
  have hdet_ne : M₀.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hM₀_inv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  have hadj : adjugate M₀ = (M₀.det * α⁻¹) • Whole.leftMulMatrix Pinv := by
    have h1 := congrArg (fun A => A * (α⁻¹ • Whole.leftMulMatrix Pinv)) (Matrix.adjugate_mul M₀)
    rw [Matrix.mul_assoc, hM₀_inv, mul_one, Matrix.smul_mul, one_mul, smul_smul] at h1
    exact h1
  -- Evaluate `separatingTest M₀ M₁ M₂` on basis vector `v = Pi.single (i₀, i₁) 1`.
  let v : Fin n × Fin n → ℝ := Pi.single (i₀, i₁) (1 : ℝ)
  have hv_eq : v = matToVec (Matrix.single i₀ i₁ (1 : ℝ)) := by
    ext ⟨a, b⟩
    by_cases ha : a = i₀ <;> by_cases hb : b = i₁
    · subst ha; subst hb; simp [v, matToVec_apply, Matrix.single]
    · subst ha; simp [v, matToVec_apply, Matrix.single, hb, Ne.symm hb]
    · subst hb; simp [v, matToVec_apply, Matrix.single, ha, Ne.symm ha]
    · simp [v, matToVec_apply, Matrix.single, ha, hb, Ne.symm ha]
  -- Compute `M₂ *ᵥ v = α • v`.
  have hM₂v : M₂.mulVec v = α • v := by
    rw [sliceMat_mulVec, hv_eq]
    ext ⟨a, b⟩
    simp only [pairDataLaw_apply, Pi.smul_apply, smul_eq_mul, matToVec_apply]
    have hdiag0 : (if a = b then X₂ a a * Matrix.single i₀ i₁ (1 : ℝ) a a else 0) = 0 := by
      split_ifs with hab
      · by_cases ha : a = i₀
        · subst ha; simp [Matrix.single, h01.symm]
        · simp [Matrix.single, Ne.symm ha]
      · rfl
    rw [hdiag0, mul_zero, add_zero]
    have hmul : ∑ k : Fin n, X₂ a k * Matrix.single i₀ i₁ (1 : ℝ) k b =
        (X₂ * Matrix.single i₀ i₁ (1 : ℝ)) a b := rfl
    rw [hmul, show X₂ * Matrix.single i₀ i₁ (1 : ℝ) = Matrix.single i₀ i₁ (1 : ℝ) by
      simp [X₂, Matrix.single_mul_single_same]]
  -- Compute `Pinv * E_{01} = E_{11}`.
  have hPinvE : Pinv * Matrix.single i₀ i₁ (1 : ℝ) = Matrix.single i₁ i₁ (1 : ℝ) := by
    ext a b
    simp only [Matrix.mul_apply, Pinv, Matrix.of_apply, Matrix.single]
    rw [Finset.sum_eq_single i₀]
    · by_cases ha : a = i₁ <;> by_cases hb : b = i₁
      · subst ha; subst hb; simp [hσ0]
      · subst ha; simp [hσ0, Ne.symm hb]
      · subst hb; simp [hσ0, ha, Ne.symm ha]
      · simp [hσ0, ha, Ne.symm ha]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  -- Compute `(M₁ * adjugate M₀ * M₂) *ᵥ v = (α * M₀.det) • v`.
  have hPinvv : (Whole.leftMulMatrix Pinv).mulVec v = matToVec (Matrix.single i₁ i₁ (1 : ℝ)) := by
    rw [hv_eq, ← sliceMat_matMulLaw n Pinv, sliceMat_mulVec, matMulLaw_matToVec, hPinvE]
  have hX₁E₁₁ : (Whole.leftMulMatrix X₁).mulVec (matToVec (Matrix.single i₁ i₁ (1 : ℝ))) = v := by
    rw [← sliceMat_matMulLaw n X₁, sliceMat_mulVec, matMulLaw_matToVec, hv_eq]
    congr 1
    simp [X₁, Matrix.single_mul_single_same]
  have hterm1 : (M₁ * adjugate M₀ * M₂).mulVec v = (α * M₀.det) • v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM₂v, hadj,
      Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul,
      show α * (M₀.det * α⁻¹) = M₀.det by field_simp,
      hPinvv, hM₁, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, hX₁E₁₁, mul_comm]
  -- Compute `M₁ *ᵥ v = 0`, hence `(M₂ * adjugate M₀ * M₁) *ᵥ v = 0`.
  have hM₁v : M₁.mulVec v = 0 := by
    rw [hM₁, hv_eq, Matrix.smul_mulVec, ← sliceMat_matMulLaw n X₁, sliceMat_mulVec,
      matMulLaw_matToVec]
    have hX₁sq : X₁ * Matrix.single i₀ i₁ (1 : ℝ) = 0 := by
      ext a b
      simp only [X₁, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i₁
      · subst hk; simp [h01]
      · simp [Ne.symm hk]
    rw [hX₁sq, matToVec_zero, smul_zero]
  have hterm2 : (M₂ * adjugate M₀ * M₁).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM₁v, Matrix.mulVec_zero, Matrix.mulVec_zero]
  -- Conclude `separatingTest M₀ M₁ M₂ ≠ 0` by evaluating on `v` at `(i₀, i₁)`.
  intro hzero
  have hv0 : (Whole.separatingTest M₀ M₁ M₂).mulVec v (i₀, i₁) = 0 := by
    rw [hzero, Matrix.zero_mulVec, Pi.zero_apply]
  unfold Whole.separatingTest at hv0
  rw [Matrix.sub_mulVec, Pi.sub_apply, hterm1, hterm2, Pi.zero_apply, sub_zero,
    Pi.smul_apply, smul_eq_mul] at hv0
  have hv1 : v (i₀, i₁) = 1 := by simp [v]
  rw [hv1, mul_one] at hv0
  exact mul_ne_zero hα hdet_ne hv0

/-- **(A6, main dichotomy theorem)** For every `n ≥ 2` and every clock-shift-equivariant pair-data
law `pairDataLaw n α β = α • T_n + β • diagEntryLaw n`, the law carries a whole (`CarriesWhole`)
if and only if its closed-triangle content `α` is nonzero. -/
theorem pairDataLaw_dichotomy {n : ℕ} (hn : 2 ≤ n) (α β : ℝ) :
    CarriesWhole (pairDataLaw n α β) ↔ α ≠ 0 := by
  constructor
  · intro hwhole hα0
    subst hα0
    exact hwhole (pairDataLaw_zero_partByPart n β)
  · intro hα
    exact carriesWhole_of_separatingTest (pairDataLaw_separatingTest_ne_zero hn hα β)

/-- **(A6, separating-test equivalence)** On the shift-equivariant family `pairDataLaw n α β`
(`n ≥ 2`), `CarriesWhole` holds iff the separating test is nonzero. -/
theorem pairDataLaw_carriesWhole_iff_separatingTest {n : ℕ} (hn : 2 ≤ n) (α β : ℝ) :
    CarriesWhole (pairDataLaw n α β) ↔ HasNonzeroSeparatingTest (pairDataLaw n α β) := by
  constructor
  · intro hwhole
    have hα : α ≠ 0 := (pairDataLaw_dichotomy hn α β).mp hwhole
    exact pairDataLaw_separatingTest_ne_zero hn hα β
  · exact carriesWhole_of_separatingTest

end ShiftInvariantDichotomy

section RankOneCounterexample

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Outer-product (rank-1 / "pure timestamp difference") matrix `(u ⊗ ubar)_{i j} = u i * ubar j`. -/
def outerProduct (u ubar : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => u i * ubar j

omit [DecidableEq ι] in
/-- **(A6, triangle-factorisation counterexample — algebraic identity, cf. ClockTheorem D2)**
On rank-1 pair data `X = u ⊗ ubar`, `Y = v ⊗ vbar`, `Z = w ⊗ wbar`, the closed-triangle trace
`tr(X * Y * Z)` collapses to a single product of three dot products:
`(ubar · v) * (vbar · w) * (wbar · u)`. -/
theorem triangle_rankOne_factorises (u ubar v vbar w wbar : ι → ℝ) :
    Matrix.trace (outerProduct u ubar * outerProduct v vbar * outerProduct w wbar) =
      dotProduct ubar v * dotProduct vbar w * dotProduct wbar u := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerProduct, Matrix.of_apply, dotProduct]
  calc
    ∑ i : ι, ∑ k : ι, (∑ j : ι, u i * ubar j * (v j * vbar k)) * (w k * wbar i)
      = ∑ i : ι, ∑ k : ι, (u i * (∑ j : ι, ubar j * v j) * vbar k) * (w k * wbar i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : ι, (∑ j : ι, ubar j * v j) * (∑ k : ι, vbar k * w k) * (wbar i * u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        symm
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ j : ι, ubar j * v j) * (∑ k : ι, vbar k * w k) * (∑ i : ι, wbar i * u i) := by
        rw [← Finset.mul_sum]

/-- A rank-1 bilinear law `(x, y) ↦ (p · x) * (q · y) • r` (such as the collapsed output of a
triangle law restricted to rank-1 timestamp-difference inputs). -/
def rankOneLaw (p q r : ι → ℝ) : BilinearLaw ι where
  toFun x :=
    { toFun := fun y => (dotProduct p x * dotProduct q y) • r
      map_add' := fun y₁ y₂ => by
        simp [dotProduct_add, mul_add, add_smul]
      map_smul' := fun c y => by
        simp [dotProduct_smul, smul_eq_mul, mul_left_comm, smul_smul] }
  map_add' x₁ x₂ := by
    refine LinearMap.ext fun y => funext fun i => ?_
    simp [dotProduct_add, add_mul, add_smul]
  map_smul' c x := by
    refine LinearMap.ext fun y => funext fun i => ?_
    simp [dotProduct_smul, smul_eq_mul, mul_assoc]

/-- **(A6, triangle-factorisation counterexample — `PartByPart`)** Every rank-1 bilinear law is
`PartByPart` (border rank ≤ 1 ≤ cut size whenever nonzero, and 0 when zero), hence never
`CarriesWhole`. -/
theorem rankOneLaw_partByPart (p q r : ι → ℝ) : PartByPart (rankOneLaw p q r) := by
  by_cases h0 : rankOneLaw p q r = 0
  · have hex0 : HasExactRankLe (rankOneLaw p q r) 0 := by
      let P : Matrix (Fin 0) ι ℝ := Matrix.of fun t _ => Fin.elim0 t
      let Q : Matrix (Fin 0) ι ℝ := Matrix.of fun t _ => Fin.elim0 t
      let R : Matrix ι (Fin 0) ℝ := Matrix.of fun _ t => Fin.elim0 t
      refine ⟨P, Q, R, fun x => ?_⟩
      ext a b
      rw [mul_diagonal_mul_apply]
      simp [sliceMat, h0]
    exact partByPart_of_exactRank_le_cutSize hex0 (Nat.zero_le _)
  · -- Nonzero rank-1 law has exact rank ≤ 1 and cut size ≥ 1.
    have hex1 : HasExactRankLe (rankOneLaw p q r) 1 := by
      let P : Matrix (Fin 1) ι ℝ := Matrix.of fun _ j => p j
      let Q : Matrix (Fin 1) ι ℝ := Matrix.of fun _ j => q j
      let R : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ => r i
      refine ⟨P, Q, R, fun x => ?_⟩
      ext a b
      rw [mul_diagonal_mul_apply]
      simp [sliceMat, rankOneLaw, P, Q, R, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm,
        mul_left_comm]
    have h1_le : 1 ≤ cutSize (rankOneLaw p q r) := by
      have hne_fl : Whole.flattening₁ (rankOneLaw p q r) ≠ 0 := h0
      have ⟨x, hx⟩ : ∃ x, Whole.flattening₁ (rankOneLaw p q r) x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne_fl (LinearMap.ext hall)
      have hpos : 0 < cutSize₁ (rankOneLaw p q r) := by
        unfold cutSize₁
        refine (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
          (M := LinearMap.range (Whole.flattening₁ (rankOneLaw p q r)))).mpr ?_
        exact ⟨⟨Whole.flattening₁ (rankOneLaw p q r) x, ⟨x, rfl⟩⟩, by
          intro heq
          exact hx (congrArg Subtype.val heq)⟩
      exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (cutSize₁_le_cutSize _))
    exact partByPart_of_exactRank_le_cutSize hex1 h1_le

theorem rankOneLaw_not_carriesWhole (p q r : ι → ℝ) : ¬ CarriesWhole (rankOneLaw p q r) :=
  fun h => h (rankOneLaw_partByPart p q r)

end RankOneCounterexample

end Unification.QuantumClassical

-- Foundation audit for every theorem in Unification.QuantumClassical
#print axioms Unification.QuantumClassical.matToVec_apply
#print axioms Unification.QuantumClassical.vecToMat_apply
#print axioms Unification.QuantumClassical.matToVec_vecToMat
#print axioms Unification.QuantumClassical.vecToMat_matToVec
#print axioms Unification.QuantumClassical.matToVec_zero
#print axioms Unification.QuantumClassical.mul_diagonal_mul_apply
#print axioms Unification.QuantumClassical.sum_eq_sum_comp_of_zero_outside
#print axioms Unification.QuantumClassical.sliceMat_mulVec
#print axioms Unification.QuantumClassical.sliceMat_eq_of_mulVec_eq
#print axioms Unification.QuantumClassical.cutSize₁_le_cutSize
#print axioms Unification.QuantumClassical.cutSize₁_le_card
#print axioms Unification.QuantumClassical.cutSize₂_le_card
#print axioms Unification.QuantumClassical.cutSize₃_le_card
#print axioms Unification.QuantumClassical.cutSize_le_card
#print axioms Unification.QuantumClassical.cutSize_unital
#print axioms Unification.QuantumClassical.hasBorderRankLe_of_exact
#print axioms Unification.QuantumClassical.hasBorderRankLe_mono
#print axioms Unification.QuantumClassical.partByPart_of_exactRank_le_cutSize
#print axioms Unification.QuantumClassical.separatingTest_eq_zero_of_hasBorderRankLe
#print axioms Unification.QuantumClassical.separatingTest_eq_zero_of_partByPart
#print axioms Unification.QuantumClassical.carriesWhole_of_separatingTest
#print axioms Unification.QuantumClassical.carriesWhole_of_hypothesis
#print axioms Unification.QuantumClassical.matMulLaw_matToVec
#print axioms Unification.QuantumClassical.sliceMat_matMulLaw
#print axioms Unification.QuantumClassical.matMulLaw_cutSize
#print axioms Unification.QuantumClassical.matMulLaw_separatingTest_ne_zero
#print axioms Unification.QuantumClassical.matMulLaw_not_partByPart
#print axioms Unification.QuantumClassical.matMulLaw_carriesWhole
#print axioms Unification.QuantumClassical.matMulLaw_not_exactRank_cutSize
#print axioms Unification.QuantumClassical.sliceMat_singlePartLaw
#print axioms Unification.QuantumClassical.singlePartLaw_partByPart
#print axioms Unification.QuantumClassical.diagLaw_cutSize
#print axioms Unification.QuantumClassical.diagLaw_partByPart
#print axioms Unification.QuantumClassical.diagLaw_not_carriesWhole
#print axioms Unification.QuantumClassical.ClockedSinglePartLaw.partByPart
#print axioms Unification.QuantumClassical.ClockedSinglePartLaw.not_carriesWhole
#print axioms Unification.QuantumClassical.pairDataLaw_one_zero
#print axioms Unification.QuantumClassical.pairDataLaw_apply
#print axioms Unification.QuantumClassical.clockConj_apply
#print axioms Unification.QuantumClassical.clockConj_diag
#print axioms Unification.QuantumClassical.pairDataLaw_shiftEquivariant
#print axioms Unification.QuantumClassical.pairDataLaw_trilinear_shiftInvariant
#print axioms Unification.QuantumClassical.pairDataLaw_zero_partByPart
#print axioms Unification.QuantumClassical.pairDataLaw_separatingTest_ne_zero
#print axioms Unification.QuantumClassical.pairDataLaw_dichotomy
#print axioms Unification.QuantumClassical.pairDataLaw_carriesWhole_iff_separatingTest
#print axioms Unification.QuantumClassical.triangle_rankOne_factorises
#print axioms Unification.QuantumClassical.rankOneLaw_partByPart
#print axioms Unification.QuantumClassical.rankOneLaw_not_carriesWhole
