import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Cosmic Web Morphology Alphabet and Sign-Flip Ensemble Symmetry

This module formalizes the finite morphology alphabet of the cosmic web
(Zel'dovich 1970; Doroshkevich 1970; Hahn et al. 2007; Forero-Romero et al. 2009)
as eigenvalue sign patterns of a real symmetric `3 × 3` deformation tensor:

* **Part 1 — The 4-Letter Morphology Alphabet (`WebClass`):**
  The four cosmic web classes `void`, `wall`, `filament`, `node` correspond bijectively
  to the count `0, 1, 2, 3 : Fin 4` of collapsed principal axes (positive eigenvalues).
* **Part 2 — Eigenvalue Counting on Real Symmetric `3 × 3` Matrices:**
  Every real symmetric `3 × 3` matrix `T` is Hermitian over `ℝ` and has three real
  eigenvalues. Its class `webClassOf T hT` determines and is uniquely determined by
  `collapsedAxesCount T hT` (`collapsedAxes_eq_iff_webClass_eq`, `webClassOf_eq_iff`).
* **Part 3 — Exact Principal-Invariant Characterization (`I₁, I₂, I₃`):**
  On nonsingular symmetric `3 × 3` tensors (`T.det ≠ 0`), the four classes are completely
  characterized by strict polynomial inequalities in the three orthogonal invariants
  `inv1 T = tr(T)`, `inv2 T = (tr(T)² - tr(T²)) / 2`, and `inv3 T = det(T)`
  (`webClass_iff_invariants`). This yields:
  - surjectivity onto all four classes (`exists_deformation_of_webClass`),
  - strict overdensity of nodes (`node_trace_pos`) and underdensity of voids (`void_trace_neg`),
  - rotation/orthogonal invariance (`webClassOf_conj_orthogonal`), and
  - exact sign-flip duality `T ↦ -T` swapping `void ↔ node` and `wall ↔ filament` (`webClassOf_neg`).
* **Part 4 — Ensemble Probability Symmetry (Doroshkevich Sign-Flip Pairing):**
  Because the four nonsingular class loci are open (hence Borel measurable) in the space
  `Sym3` of real symmetric `3 × 3` matrices, every sign-flip-invariant Borel measure `μ`
  assigning zero measure to `{T | det T = 0}` (including any centred non-degenerate
  Gaussian ensemble, such as Doroshkevich 1970) satisfies
  `μ (classSet .void) = μ (classSet .node)`,
  `μ (classSet .wall) = μ (classSet .filament)`, and (when `μ` is a probability measure)
  `μ (classSet .void) + μ (classSet .wall) = 1 / 2`.
-/

namespace Unification.CosmicWebAlphabet

open Matrix MeasureTheory Set Finset

/-! ## Part 1: The 4-Letter Morphology Alphabet -/

/-- The four-letter cosmic web morphology alphabet indexed by the number of collapsed axes. -/
inductive WebClass : Type
  | void      -- 0 positive eigenvalues (0 collapsed axes)
  | wall      -- 1 positive eigenvalue  (1 collapsed axis)
  | filament  -- 2 positive eigenvalues (2 collapsed axes)
  | node      -- 3 positive eigenvalues (3 collapsed axes)
  deriving DecidableEq, Repr

namespace WebClass

/-- Number of collapsed principal axes (`0..3`) corresponding to a morphology class. -/
def collapsedAxes : WebClass → Fin 4
  | void     => ⟨0, by decide⟩
  | wall     => ⟨1, by decide⟩
  | filament => ⟨2, by decide⟩
  | node     => ⟨3, by decide⟩

/-- Morphology class determined by the number of collapsed principal axes (`0..3`). -/
def ofCollapsedAxes : Fin 4 → WebClass
  | ⟨0, _⟩ => void
  | ⟨1, _⟩ => wall
  | ⟨2, _⟩ => filament
  | ⟨3, _⟩ => node

/-- Sign-flip dual class (`void ↔ node`, `wall ↔ filament`). -/
def dual : WebClass → WebClass
  | void     => node
  | wall     => filament
  | filament => wall
  | node     => void

@[simp] theorem ofCollapsedAxes_collapsedAxes (c : WebClass) :
    ofCollapsedAxes c.collapsedAxes = c := by
  cases c <;> rfl

@[simp] theorem collapsedAxes_ofCollapsedAxes (k : Fin 4) :
    (ofCollapsedAxes k).collapsedAxes = k := by
  fin_cases k <;> rfl

/-- Exact equivalence between the morphology alphabet and `Fin 4`. -/
def equivFin4 : WebClass ≃ Fin 4 where
  toFun := collapsedAxes
  invFun := ofCollapsedAxes
  left_inv := ofCollapsedAxes_collapsedAxes
  right_inv := collapsedAxes_ofCollapsedAxes

instance : Fintype WebClass := Fintype.ofEquiv (Fin 4) equivFin4.symm

theorem card_webClass : Fintype.card WebClass = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

@[simp] theorem dual_dual (c : WebClass) : c.dual.dual = c := by
  cases c <;> rfl

theorem dual_collapsedAxes_val (c : WebClass) :
    c.dual.collapsedAxes.val = 3 - c.collapsedAxes.val := by
  cases c <;> rfl

end WebClass

/-! ## Part 2: Eigenvalue Counting on Real Symmetric `3 × 3` Deformation Tensors -/

/-- Every real symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {n : Type*} {T : Matrix n n ℝ} (hT : T.IsSymm) :
    T.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hT

/-- The three real eigenvalues of a real symmetric `3 × 3` deformation tensor. -/
noncomputable def eigenvalues3 (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) : Fin 3 → ℝ :=
  (isHermitian_of_isSymm hT).eigenvalues

/-- The count (`0..3`) of strictly positive eigenvalues (collapsed principal axes). -/
noncomputable def collapsedAxesCount (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) : Fin 4 :=
  ⟨(Finset.univ.filter fun i : Fin 3 => 0 < eigenvalues3 T hT i).card,
    Nat.lt_succ_of_le (by
      calc (Finset.univ.filter fun i : Fin 3 => 0 < eigenvalues3 T hT i).card
          ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
        _ = 3 := by simp)⟩

/-- The cosmic web morphology class of a real symmetric `3 × 3` deformation tensor. -/
noncomputable def webClassOf (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) : WebClass :=
  WebClass.ofCollapsedAxes (collapsedAxesCount T hT)

/-- The morphology class uniquely determines the number of collapsed axes. -/
@[simp] theorem webClassOf_collapsedAxes (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) :
    (webClassOf T hT).collapsedAxes = collapsedAxesCount T hT :=
  WebClass.collapsedAxes_ofCollapsedAxes _

/-- The number of collapsed axes determines and is determined by the morphology class. -/
theorem collapsedAxes_eq_iff_webClass_eq
    (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) (hT₁ : T₁.IsSymm) (hT₂ : T₂.IsSymm) :
    collapsedAxesCount T₁ hT₁ = collapsedAxesCount T₂ hT₂ ↔
      webClassOf T₁ hT₁ = webClassOf T₂ hT₂ := by
  constructor
  · intro h
    simp [webClassOf, h]
  · intro h
    have := congrArg WebClass.collapsedAxes h
    simpa using this

/-- A deformation tensor lies in class `c` iff its collapsed-axis count equals `c.collapsedAxes`. -/
theorem webClassOf_eq_iff (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) (c : WebClass) :
    webClassOf T hT = c ↔ collapsedAxesCount T hT = c.collapsedAxes := by
  constructor
  · rintro rfl
    simp
  · intro h
    simp [webClassOf, h]

/-- Every real symmetric `3 × 3` deformation tensor belongs to a unique morphology class. -/
theorem existsUnique_webClass (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) :
    ∃! c : WebClass, collapsedAxesCount T hT = c.collapsedAxes :=
  ⟨webClassOf T hT, (webClassOf_collapsedAxes T hT).symm, fun c hc =>
    ((webClassOf_eq_iff T hT c).2 hc).symm⟩

/-! ## Part 3: Principal Invariants `(I₁, I₂, I₃)` and Exact Classification -/

/-- First principal invariant `I₁(T) = tr(T) = λ₁ + λ₂ + λ₃` (linear overdensity `δ`). -/
def inv1 (T : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := T.trace

/-- Second principal invariant `I₂(T) = (tr(T)² - tr(T²)) / 2 = λ₁λ₂ + λ₂λ₃ + λ₃λ₁`. -/
noncomputable def inv2 (T : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (T.trace ^ 2 - (T * T).trace) / 2

/-- Third principal invariant `I₃(T) = det(T) = λ₁λ₂λ₃`. -/
def inv3 (T : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := T.det

private theorem spectral_decomp_real (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) :
    let hH := isHermitian_of_isSymm hT
    let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    T = U * Matrix.diagonal (eigenvalues3 T hT) * Uᵀ ∧ U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
  intro hH U
  have hspec := hH.spectral_theorem
  have hmem := Unitary.mem_iff.1 hH.eigenvectorUnitary.2
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem.2
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem.1
  have hT_eq : T = U * Matrix.diagonal (eigenvalues3 T hT) * Uᵀ := by
    simpa [U, eigenvalues3, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.comp_def, Matrix.mul_assoc] using hspec
  exact ⟨hT_eq, hU_mul, hU_mul'⟩

theorem inv1_eq_sum_eigenvalues (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) :
    inv1 T = eigenvalues3 T hT 0 + eigenvalues3 T hT 1 + eigenvalues3 T hT 2 := by
  have h := (isHermitian_of_isSymm hT).trace_eq_sum_eigenvalues
  rw [inv1, h]
  simp [eigenvalues3, Fin.sum_univ_three, RCLike.ofReal_real_eq_id]

theorem trace_sq_eq_sum_sq_eigenvalues (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) :
    (T * T).trace =
      eigenvalues3 T hT 0 ^ 2 + eigenvalues3 T hT 1 ^ 2 + eigenvalues3 T hT 2 ^ 2 := by
  obtain ⟨hT_eq, hUU, hU'U⟩ := spectral_decomp_real T hT
  set U : Matrix (Fin 3) (Fin 3) ℝ :=
    ((isHermitian_of_isSymm hT).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (eigenvalues3 T hT)
  have hTT : T * T = U * (D * D) * Uᵀ := by
    calc T * T = (U * D * Uᵀ) * (U * D * Uᵀ) := by rw [hT_eq]
      _ = U * D * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * D * 1 * D * Uᵀ := by rw [hU'U]
      _ = U * (D * D) * Uᵀ := by simp [Matrix.mul_assoc]
  rw [hTT, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]
  rw [show D * D = Matrix.diagonal (fun i => eigenvalues3 T hT i * eigenvalues3 T hT i) by
    simp [D, Matrix.diagonal_mul_diagonal]]
  simp [Matrix.trace_diagonal, Fin.sum_univ_three, sq]

theorem inv2_eq_elem_symm2 (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) :
    inv2 T =
      eigenvalues3 T hT 0 * eigenvalues3 T hT 1 +
      eigenvalues3 T hT 1 * eigenvalues3 T hT 2 +
      eigenvalues3 T hT 2 * eigenvalues3 T hT 0 := by
  rw [inv2, show T.trace = inv1 T from rfl, inv1_eq_sum_eigenvalues T hT,
    trace_sq_eq_sum_sq_eigenvalues T hT]
  ring

theorem inv3_eq_prod_eigenvalues (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) :
    inv3 T = eigenvalues3 T hT 0 * eigenvalues3 T hT 1 * eigenvalues3 T hT 2 := by
  have h := (isHermitian_of_isSymm hT).det_eq_prod_eigenvalues
  rw [inv3, h]
  simp [eigenvalues3, Fin.prod_univ_three]

/-- Algebraic sign-counting helper on three nonzero reals. -/
private noncomputable def countPos3 (a b c : ℝ) : ℕ :=
  (if 0 < a then 1 else 0) + (if 0 < b then 1 else 0) + (if 0 < c then 1 else 0)

private theorem collapsedAxesCount_val_eq_countPos3 (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) :
    (collapsedAxesCount T hT).val =
      countPos3 (eigenvalues3 T hT 0) (eigenvalues3 T hT 1) (eigenvalues3 T hT 2) := by
  simp only [collapsedAxesCount, countPos3, Finset.card_filter, Fin.sum_univ_three]

private theorem countPos3_eq_three_iff {a b c : ℝ} (h : a * b * c ≠ 0) :
    countPos3 a b c = 3 ↔ 0 < a + b + c ∧ 0 < a * b + b * c + c * a ∧ 0 < a * b * c := by
  have ha : a ≠ 0 := fun ha0 => h (by simp [ha0])
  have hb : b ≠ 0 := fun hb0 => h (by simp [hb0])
  have hc : c ≠ 0 := fun hc0 => h (by simp [hc0])
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos <;>
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · -- (-,-,-)
    simp only [countPos3, not_lt.mpr (le_of_lt ha_neg), not_lt.mpr (le_of_lt hb_neg),
      not_lt.mpr (le_of_lt hc_neg), ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨h1, _, _⟩; linarith
  · -- (-,-,+)
    simp only [countPos3, not_lt.mpr (le_of_lt ha_neg), not_lt.mpr (le_of_lt hb_neg), hc_pos,
      ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨h1, h2, _⟩
      have : a * b + b * c + c * a < 0 := by nlinarith
      linarith
  · -- (-,+,-)
    simp only [countPos3, not_lt.mpr (le_of_lt ha_neg), hb_pos, not_lt.mpr (le_of_lt hc_neg),
      ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨h1, h2, _⟩
      have : a * b + b * c + c * a < 0 := by nlinarith
      linarith
  · -- (-,+,+)
    simp only [countPos3, not_lt.mpr (le_of_lt ha_neg), hb_pos, hc_pos, ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨_, _, h3⟩
      have : a * b * c < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha_neg hb_pos) hc_pos
      linarith
  · -- (+,-,-)
    simp only [countPos3, ha_pos, not_lt.mpr (le_of_lt hb_neg), not_lt.mpr (le_of_lt hc_neg),
      ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨h1, h2, _⟩
      have : a * b + b * c + c * a < 0 := by nlinarith
      linarith
  · -- (+,-,+)
    simp only [countPos3, ha_pos, not_lt.mpr (le_of_lt hb_neg), hc_pos, ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨_, _, h3⟩
      have : a * b * c < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos hb_neg) hc_pos
      linarith
  · -- (+,+,-)
    simp only [countPos3, ha_pos, hb_pos, not_lt.mpr (le_of_lt hc_neg), ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨_, _, h3⟩
      have : a * b * c < 0 := mul_neg_of_pos_of_neg (mul_pos ha_pos hb_pos) hc_neg
      linarith
  · -- (+,+,+)
    simp only [countPos3, ha_pos, hb_pos, hc_pos, ↓reduceIte]
    constructor
    · intro _
      refine ⟨by linarith, by nlinarith, mul_pos (mul_pos ha_pos hb_pos) hc_pos⟩
    · intro _; norm_num

private theorem countPos3_neg {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    countPos3 (-a) (-b) (-c) + countPos3 a b c = 3 := by
  have aux : ∀ x : ℝ, x ≠ 0 →
      (if 0 < -x then (1 : ℕ) else 0) + (if 0 < x then 1 else 0) = 1 := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · simp [neg_pos.mpr hx_neg, not_lt.mpr (le_of_lt hx_neg)]
    · simp [hx_pos, not_lt.mpr (le_of_lt (neg_lt_zero.mpr hx_pos))]
  simp only [countPos3]
  have ha' := aux a ha
  have hb' := aux b hb
  have hc' := aux c hc
  omega

private theorem countPos3_eq_zero_iff {a b c : ℝ} (h : a * b * c ≠ 0) :
    countPos3 a b c = 0 ↔ a + b + c < 0 ∧ 0 < a * b + b * c + c * a ∧ a * b * c < 0 := by
  have ha : a ≠ 0 := fun ha0 => h (by simp [ha0])
  have hb : b ≠ 0 := fun hb0 => h (by simp [hb0])
  have hc : c ≠ 0 := fun hc0 => h (by simp [hc0])
  have hneg : (-a) * (-b) * (-c) ≠ 0 := by
    intro H; apply h; linarith
  have hiff := countPos3_eq_three_iff hneg
  have hsum := countPos3_neg ha hb hc
  have hcnt : countPos3 (-a) (-b) (-c) = 3 ↔ countPos3 a b c = 0 := by omega
  rw [← hcnt, hiff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

private theorem countPos3_eq_one_iff {a b c : ℝ} (h : a * b * c ≠ 0) :
    countPos3 a b c = 1 ↔ 0 < a * b * c ∧ (a + b + c < 0 ∨ a * b + b * c + c * a < 0) := by
  have ha : a ≠ 0 := fun ha0 => h (by simp [ha0])
  have hb : b ≠ 0 := fun hb0 => h (by simp [hb0])
  have hc : c ≠ 0 := fun hc0 => h (by simp [hc0])
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos <;>
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · -- (-,-,-): abc < 0
    simp only [countPos3, not_lt.mpr (le_of_lt ha_neg), not_lt.mpr (le_of_lt hb_neg),
      not_lt.mpr (le_of_lt hc_neg), ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨h3, _⟩
      have : a * b * c < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha_neg hb_neg) hc_neg
      linarith
  · -- (-,-,+): count = 1, abc > 0
    simp only [countPos3, not_lt.mpr (le_of_lt ha_neg), not_lt.mpr (le_of_lt hb_neg), hc_pos,
      ↓reduceIte]
    constructor
    · intro _
      refine ⟨mul_pos (mul_pos_of_neg_of_neg ha_neg hb_neg) hc_pos, ?_⟩
      by_cases hs : a + b + c < 0
      · exact Or.inl hs
      · exact Or.inr (by nlinarith)
    · intro _; norm_num
  · -- (-,+,-): count = 1, abc > 0
    simp only [countPos3, not_lt.mpr (le_of_lt ha_neg), hb_pos, not_lt.mpr (le_of_lt hc_neg),
      ↓reduceIte]
    constructor
    · intro _
      refine ⟨mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha_neg hb_pos) hc_neg, ?_⟩
      by_cases hs : a + b + c < 0
      · exact Or.inl hs
      · exact Or.inr (by nlinarith)
    · intro _; norm_num
  · -- (-,+,+): abc < 0
    simp only [countPos3, not_lt.mpr (le_of_lt ha_neg), hb_pos, hc_pos, ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨h3, _⟩
      have : a * b * c < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha_neg hb_pos) hc_pos
      linarith
  · -- (+,-,-): count = 1, abc > 0
    simp only [countPos3, ha_pos, not_lt.mpr (le_of_lt hb_neg), not_lt.mpr (le_of_lt hc_neg),
      ↓reduceIte]
    constructor
    · intro _
      refine ⟨mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha_pos hb_neg) hc_neg, ?_⟩
      by_cases hs : a + b + c < 0
      · exact Or.inl hs
      · exact Or.inr (by nlinarith)
    · intro _; norm_num
  · -- (+,-,+): abc < 0
    simp only [countPos3, ha_pos, not_lt.mpr (le_of_lt hb_neg), hc_pos, ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨h3, _⟩
      have : a * b * c < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos hb_neg) hc_pos
      linarith
  · -- (+,+,-): abc < 0
    simp only [countPos3, ha_pos, hb_pos, not_lt.mpr (le_of_lt hc_neg), ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨h3, _⟩
      have : a * b * c < 0 := mul_neg_of_pos_of_neg (mul_pos ha_pos hb_pos) hc_neg
      linarith
  · -- (+,+,+): count = 3
    simp only [countPos3, ha_pos, hb_pos, hc_pos, ↓reduceIte]
    constructor
    · intro H; omega
    · rintro ⟨_, h1 | h2⟩ <;> nlinarith

private theorem countPos3_eq_two_iff {a b c : ℝ} (h : a * b * c ≠ 0) :
    countPos3 a b c = 2 ↔ a * b * c < 0 ∧ (0 < a + b + c ∨ a * b + b * c + c * a < 0) := by
  have ha : a ≠ 0 := fun ha0 => h (by simp [ha0])
  have hb : b ≠ 0 := fun hb0 => h (by simp [hb0])
  have hc : c ≠ 0 := fun hc0 => h (by simp [hc0])
  have hneg : (-a) * (-b) * (-c) ≠ 0 := by
    intro H; apply h; linarith
  have hiff := countPos3_eq_one_iff hneg
  have hsum := countPos3_neg ha hb hc
  have hcnt : countPos3 (-a) (-b) (-c) = 1 ↔ countPos3 a b c = 2 := by omega
  rw [← hcnt, hiff]
  constructor
  · rintro ⟨h3, h1 | h2⟩
    · exact ⟨by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
  · rintro ⟨h3, h1 | h2⟩
    · exact ⟨by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩

/-- Exact characterization of the four morphology classes on nonsingular symmetric `3 × 3`
deformation tensors purely in terms of strict polynomial inequalities on `(I₁, I₂, I₃)`. -/
theorem webClass_iff_invariants (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm)
    (hdet : T.det ≠ 0) (c : WebClass) :
    webClassOf T hT = c ↔
      match c with
      | .void     => inv1 T < 0 ∧ 0 < inv2 T ∧ inv3 T < 0
      | .wall     => 0 < inv3 T ∧ (inv1 T < 0 ∨ inv2 T < 0)
      | .filament => inv3 T < 0 ∧ (0 < inv1 T ∨ inv2 T < 0)
      | .node     => 0 < inv1 T ∧ 0 < inv2 T ∧ 0 < inv3 T := by
  have hprod : eigenvalues3 T hT 0 * eigenvalues3 T hT 1 * eigenvalues3 T hT 2 ≠ 0 := by
    rw [← inv3_eq_prod_eigenvalues T hT]; exact hdet
  rw [webClassOf_eq_iff, Fin.ext_iff, collapsedAxesCount_val_eq_countPos3,
    inv1_eq_sum_eigenvalues T hT, inv2_eq_elem_symm2 T hT, inv3_eq_prod_eigenvalues T hT]
  cases c
  · exact countPos3_eq_zero_iff hprod
  · exact countPos3_eq_one_iff hprod
  · exact countPos3_eq_two_iff hprod
  · exact countPos3_eq_three_iff hprod

/-- Every node (all 3 eigenvalues positive) has strictly positive linear overdensity `tr(T) > 0`. -/
theorem node_trace_pos (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm)
    (hnode : webClassOf T hT = .node) : 0 < inv1 T := by
  have hcard : (Finset.univ.filter fun i : Fin 3 => 0 < eigenvalues3 T hT i).card = 3 := by
    have := (webClassOf_eq_iff T hT .node).1 hnode
    simpa [collapsedAxesCount, WebClass.collapsedAxes] using congrArg Fin.val this
  have hall : ∀ i : Fin 3, 0 < eigenvalues3 T hT i := by
    have hEq : (Finset.univ.filter fun i : Fin 3 => 0 < eigenvalues3 T hT i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard])
    intro i
    have hi : i ∈ Finset.univ.filter (fun i : Fin 3 => 0 < eigenvalues3 T hT i) := by
      rw [hEq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.1 hi).2
  rw [inv1_eq_sum_eigenvalues T hT]
  linarith [hall 0, hall 1, hall 2]

/-- Every nonsingular void has strictly negative linear overdensity `tr(T) < 0`. -/
theorem void_trace_neg (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm)
    (hdet : T.det ≠ 0) (hvoid : webClassOf T hT = .void) : inv1 T < 0 :=
  ((webClass_iff_invariants T hT hdet .void).1 hvoid).1

/-- Every void (even singular) has non-positive linear overdensity `tr(T) ≤ 0`. -/
theorem void_trace_nonpos (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm)
    (hvoid : webClassOf T hT = .void) : inv1 T ≤ 0 := by
  have hcard : (Finset.univ.filter fun i : Fin 3 => 0 < eigenvalues3 T hT i).card = 0 := by
    have := (webClassOf_eq_iff T hT .void).1 hvoid
    simpa [collapsedAxesCount, WebClass.collapsedAxes] using congrArg Fin.val this
  have hle : ∀ i : Fin 3, eigenvalues3 T hT i ≤ 0 := by
    intro i
    by_contra hlt
    push_neg at hlt
    have hi : i ∈ Finset.univ.filter (fun i : Fin 3 => 0 < eigenvalues3 T hT i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩
    have hpos : 0 < (Finset.univ.filter fun i : Fin 3 => 0 < eigenvalues3 T hT i).card :=
      Finset.card_pos.2 ⟨i, hi⟩
    omega
  rw [inv1_eq_sum_eigenvalues T hT]
  linarith [hle 0, hle 1, hle 2]

/-- Helper for diagonal matrices: invariants. -/
private theorem inv1_diagonal (d : Fin 3 → ℝ) :
    inv1 (Matrix.diagonal d) = d 0 + d 1 + d 2 := by
  simp [inv1, Matrix.trace_diagonal, Fin.sum_univ_three]

private theorem inv2_diagonal (d : Fin 3 → ℝ) :
    inv2 (Matrix.diagonal d) = d 0 * d 1 + d 1 * d 2 + d 2 * d 0 := by
  have hsq : (Matrix.diagonal d * Matrix.diagonal d).trace = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace_diagonal, Fin.sum_univ_three, sq]
  rw [inv2, show (Matrix.diagonal d).trace = inv1 (Matrix.diagonal d) from rfl,
    inv1_diagonal, hsq]
  ring

private theorem inv3_diagonal (d : Fin 3 → ℝ) :
    inv3 (Matrix.diagonal d) = d 0 * d 1 * d 2 := by
  simp [inv3, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Surjectivity: every morphology class in the 4-letter alphabet is realized by a
nonsingular real symmetric `3 × 3` deformation tensor. -/
theorem exists_deformation_of_webClass (c : WebClass) :
    ∃ (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm), T.det ≠ 0 ∧ webClassOf T hT = c := by
  cases c
  · refine ⟨Matrix.diagonal ![-1, -1, -1], Matrix.isSymm_diagonal _, ?_, ?_⟩
    · simp [Matrix.det_diagonal, Fin.prod_univ_three]
    · rw [webClass_iff_invariants _ _ (by simp [Matrix.det_diagonal, Fin.prod_univ_three])]
      simp only [inv1_diagonal, inv2_diagonal, inv3_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      norm_num
  · refine ⟨Matrix.diagonal ![1, -1, -1], Matrix.isSymm_diagonal _, ?_, ?_⟩
    · simp [Matrix.det_diagonal, Fin.prod_univ_three]
    · rw [webClass_iff_invariants _ _ (by simp [Matrix.det_diagonal, Fin.prod_univ_three])]
      simp only [inv1_diagonal, inv2_diagonal, inv3_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      norm_num
  · refine ⟨Matrix.diagonal ![1, 1, -1], Matrix.isSymm_diagonal _, ?_, ?_⟩
    · simp [Matrix.det_diagonal, Fin.prod_univ_three]
    · rw [webClass_iff_invariants _ _ (by simp [Matrix.det_diagonal, Fin.prod_univ_three])]
      simp only [inv1_diagonal, inv2_diagonal, inv3_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      norm_num
  · refine ⟨Matrix.diagonal ![1, 1, 1], Matrix.isSymm_diagonal _, ?_, ?_⟩
    · simp [Matrix.det_diagonal, Fin.prod_univ_three]
    · rw [webClass_iff_invariants _ _ (by simp [Matrix.det_diagonal, Fin.prod_univ_three])]
      simp only [inv1_diagonal, inv2_diagonal, inv3_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      norm_num

/-- Rotation / orthogonal invariance: conjugating a nonsingular real symmetric `3 × 3`
deformation tensor by any orthogonal matrix `Q` preserves its morphology class. -/
theorem webClassOf_conj_orthogonal (T Q : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm)
    (hdet : T.det ≠ 0) (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) :
    let hQTQ : (Q * T * Qᵀ).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, hT.eq, Matrix.mul_assoc]
    webClassOf (Q * T * Qᵀ) hQTQ = webClassOf T hT := by
  intro hQTQ
  have hinv1 : inv1 (Q * T * Qᵀ) = inv1 T := by
    rw [inv1, inv1, Matrix.trace_mul_cycle, hQ2, Matrix.one_mul]
  have htrsq : ((Q * T * Qᵀ) * (Q * T * Qᵀ)).trace = (T * T).trace := by
    have hmul : (Q * T * Qᵀ) * (Q * T * Qᵀ) = Q * (T * T) * Qᵀ := by
      calc (Q * T * Qᵀ) * (Q * T * Qᵀ)
          = Q * T * (Qᵀ * Q) * T * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * T * 1 * T * Qᵀ := by rw [hQ2]
        _ = Q * (T * T) * Qᵀ := by simp [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hQ2, Matrix.one_mul]
  have hinv2 : inv2 (Q * T * Qᵀ) = inv2 T := by
    rw [inv2, inv2, show (Q * T * Qᵀ).trace = inv1 (Q * T * Qᵀ) from rfl,
      show T.trace = inv1 T from rfl, hinv1, htrsq]
  have hdetQ : Q.det * Qᵀ.det = 1 := by
    rw [← Matrix.det_mul, hQ1, Matrix.det_one]
  have hinv3 : inv3 (Q * T * Qᵀ) = inv3 T := by
    calc inv3 (Q * T * Qᵀ) = Q.det * T.det * Qᵀ.det := by simp [inv3, Matrix.det_mul]
      _ = (Q.det * Qᵀ.det) * T.det := by ring
      _ = inv3 T := by rw [hdetQ, one_mul]; rfl
  have hdet' : (Q * T * Qᵀ).det ≠ 0 := by
    change inv3 (Q * T * Qᵀ) ≠ 0; rw [hinv3]; exact hdet
  rw [webClass_iff_invariants (Q * T * Qᵀ) hQTQ hdet' (webClassOf T hT)]
  have horig := (webClass_iff_invariants T hT hdet (webClassOf T hT)).1 rfl
  rw [hinv1, hinv2, hinv3]
  exact horig

/-- Negation invariants: `I₁(-T) = -I₁(T)`, `I₂(-T) = I₂(T)`, `I₃(-T) = -I₃(T)`. -/
theorem inv1_neg (T : Matrix (Fin 3) (Fin 3) ℝ) : inv1 (-T) = -inv1 T := by
  simp [inv1]

theorem inv2_neg (T : Matrix (Fin 3) (Fin 3) ℝ) : inv2 (-T) = inv2 T := by
  simp [inv2]

theorem inv3_neg (T : Matrix (Fin 3) (Fin 3) ℝ) : inv3 (-T) = -inv3 T := by
  rw [inv3, inv3, Matrix.det_neg, Fintype.card_fin]
  norm_num

/-- Exact sign-flip duality: negating a nonsingular real symmetric `3 × 3` deformation
tensor maps its morphology class to the dual class (`void ↔ node`, `wall ↔ filament`). -/
theorem webClassOf_neg (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm) (hdet : T.det ≠ 0) :
    webClassOf (-T) hT.neg = (webClassOf T hT).dual := by
  have hdet_neg : (-T).det ≠ 0 := by
    change inv3 (-T) ≠ 0; rw [inv3_neg]; exact neg_ne_zero.2 hdet
  rw [webClass_iff_invariants (-T) hT.neg hdet_neg (webClassOf T hT).dual]
  have horig := (webClass_iff_invariants T hT hdet (webClassOf T hT)).1 rfl
  cases hc : webClassOf T hT <;>
    simp only [hc, WebClass.dual, inv1_neg, inv2_neg, inv3_neg] at horig ⊢
  · -- void -> node
    exact ⟨by linarith [horig.1], horig.2.1, by linarith [horig.2.2]⟩
  · -- wall -> filament
    refine ⟨by linarith [horig.1], ?_⟩
    rcases horig.2 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr h2
  · -- filament -> wall
    refine ⟨by linarith [horig.1], ?_⟩
    rcases horig.2 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr h2
  · -- node -> void
    exact ⟨by linarith [horig.1], horig.2.1, by linarith [horig.2.2]⟩

/-- On nonsingular deformation tensors, negating `T` complements the collapsed-axis count
`k ↦ 3 - k`. -/
theorem collapsedAxesCount_neg_val (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm)
    (hdet : T.det ≠ 0) :
    (collapsedAxesCount (-T) hT.neg).val = 3 - (collapsedAxesCount T hT).val := by
  rw [← webClassOf_collapsedAxes (-T) hT.neg, webClassOf_neg T hT hdet,
    WebClass.dual_collapsedAxes_val, webClassOf_collapsedAxes]

/-! ## Part 4: Ensemble Probability Symmetry Under Sign Flip -/

/-- The subspace of real symmetric `3 × 3` deformation tensors, equipped with its subspace
topology and Borel measurable structure. -/
abbrev Sym3 := { T : Matrix (Fin 3) (Fin 3) ℝ // T.IsSymm }

instance : MeasurableSpace Sym3 := borel Sym3

instance : BorelSpace Sym3 := ⟨rfl⟩

instance : Neg Sym3 where
  neg T := ⟨-T.1, T.2.neg⟩

@[simp] theorem neg_val (T : Sym3) : (-T).1 = -T.1 := rfl

@[simp] theorem neg_neg_sym3 (T : Sym3) : -(-T) = T := by
  ext i j
  simp

theorem continuous_neg_sym3 : Continuous (Neg.neg : Sym3 → Sym3) :=
  Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _

theorem measurable_neg_sym3 :
    Measurable (Neg.neg : Sym3 → Sym3) :=
  continuous_neg_sym3.measurable

/-- Full class locus of morphology `c` inside `Sym3`. -/
def classSet (c : WebClass) : Set Sym3 :=
  { T : Sym3 | webClassOf T.1 T.2 = c }

/-- Singular (degenerate) locus `{ T ∈ Sym3 | det T = 0 }`. -/
def singularSet : Set Sym3 :=
  { T : Sym3 | T.1.det = 0 }

/-- Nonsingular class locus `{ T ∈ Sym3 | det T ≠ 0 ∧ webClassOf T = c }`. -/
def nonsingClassSet (c : WebClass) : Set Sym3 :=
  { T : Sym3 | T.1.det ≠ 0 ∧ webClassOf T.1 T.2 = c }

private theorem continuous_entry_sym3 (i j : Fin 3) :
    Continuous (fun T : Sym3 => T.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem continuous_inv1_sym3 : Continuous (fun T : Sym3 => inv1 T.1) := by
  have h : (fun T : Sym3 => inv1 T.1) =
      fun T : Sym3 => T.1 0 0 + T.1 1 1 + T.1 2 2 := by
    funext T
    simp [inv1, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  rw [h]
  exact ((continuous_entry_sym3 0 0).add (continuous_entry_sym3 1 1)).add
    (continuous_entry_sym3 2 2)

private theorem continuous_inv2_sym3 : Continuous (fun T : Sym3 => inv2 T.1) := by
  unfold inv2
  have htr : Continuous (fun T : Sym3 => T.1.trace) := continuous_inv1_sym3
  have hmul : Continuous (fun T : Sym3 => T.1 * T.1) :=
    continuous_subtype_val.mul continuous_subtype_val
  have hentry : ∀ i j : Fin 3, Continuous (fun T : Sym3 => (T.1 * T.1) i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hmul)
  have htrsq : Continuous (fun T : Sym3 => (T.1 * T.1).trace) := by
    have h : (fun T : Sym3 => (T.1 * T.1).trace) =
        fun T : Sym3 => (T.1 * T.1) 0 0 + (T.1 * T.1) 1 1 + (T.1 * T.1) 2 2 := by
      funext T
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    rw [h]
    exact ((hentry 0 0).add (hentry 1 1)).add (hentry 2 2)
  exact ((htr.pow 2).sub htrsq).div_const 2

private theorem continuous_inv3_sym3 : Continuous (fun T : Sym3 => inv3 T.1) := by
  unfold inv3
  exact continuous_subtype_val.matrix_det

/-- Every nonsingular cosmic web class locus is open in `Sym3`. -/
theorem isOpen_nonsingClassSet (c : WebClass) : IsOpen (nonsingClassSet c) := by
  have h1 := continuous_inv1_sym3
  have h2 := continuous_inv2_sym3
  have h3 := continuous_inv3_sym3
  have h0 : Continuous (fun _ : Sym3 => (0 : ℝ)) := continuous_const
  have hEq : nonsingClassSet c =
      match c with
      | .void     => { T : Sym3 | inv1 T.1 < 0 ∧ 0 < inv2 T.1 ∧ inv3 T.1 < 0 }
      | .wall     => { T : Sym3 | 0 < inv3 T.1 ∧ (inv1 T.1 < 0 ∨ inv2 T.1 < 0) }
      | .filament => { T : Sym3 | inv3 T.1 < 0 ∧ (0 < inv1 T.1 ∨ inv2 T.1 < 0) }
      | .node     => { T : Sym3 | 0 < inv1 T.1 ∧ 0 < inv2 T.1 ∧ 0 < inv3 T.1 } := by
    ext T
    cases c
    · constructor
      · rintro ⟨hdet, hc⟩; exact (webClass_iff_invariants T.1 T.2 hdet .void).1 hc
      · rintro ⟨hi1, hi2, hi3⟩
        have hdet : T.1.det ≠ 0 := ne_of_lt hi3
        exact ⟨hdet, (webClass_iff_invariants T.1 T.2 hdet .void).2 ⟨hi1, hi2, hi3⟩⟩
    · constructor
      · rintro ⟨hdet, hc⟩; exact (webClass_iff_invariants T.1 T.2 hdet .wall).1 hc
      · rintro ⟨hi3, hrest⟩
        have hdet : T.1.det ≠ 0 := ne_of_gt hi3
        exact ⟨hdet, (webClass_iff_invariants T.1 T.2 hdet .wall).2 ⟨hi3, hrest⟩⟩
    · constructor
      · rintro ⟨hdet, hc⟩; exact (webClass_iff_invariants T.1 T.2 hdet .filament).1 hc
      · rintro ⟨hi3, hrest⟩
        have hdet : T.1.det ≠ 0 := ne_of_lt hi3
        exact ⟨hdet, (webClass_iff_invariants T.1 T.2 hdet .filament).2 ⟨hi3, hrest⟩⟩
    · constructor
      · rintro ⟨hdet, hc⟩; exact (webClass_iff_invariants T.1 T.2 hdet .node).1 hc
      · rintro ⟨hi1, hi2, hi3⟩
        have hdet : T.1.det ≠ 0 := ne_of_gt hi3
        exact ⟨hdet, (webClass_iff_invariants T.1 T.2 hdet .node).2 ⟨hi1, hi2, hi3⟩⟩
  rw [hEq]
  cases c <;> dsimp only
  · exact (isOpen_lt h1 h0).inter ((isOpen_lt h0 h2).inter (isOpen_lt h3 h0))
  · exact (isOpen_lt h0 h3).inter ((isOpen_lt h1 h0).union (isOpen_lt h2 h0))
  · exact (isOpen_lt h3 h0).inter ((isOpen_lt h0 h1).union (isOpen_lt h2 h0))
  · exact (isOpen_lt h0 h1).inter ((isOpen_lt h0 h2).inter (isOpen_lt h0 h3))

theorem measurableSet_nonsingClassSet (c : WebClass) :
    MeasurableSet (nonsingClassSet c) :=
  (isOpen_nonsingClassSet c).measurableSet

theorem preimage_neg_nonsingClassSet (c : WebClass) :
    (Neg.neg : Sym3 → Sym3) ⁻¹' (nonsingClassSet c) = nonsingClassSet c.dual := by
  ext T
  simp only [Set.mem_preimage, nonsingClassSet, Set.mem_setOf_eq, neg_val]
  have hdet_iff : (-T.1).det ≠ 0 ↔ T.1.det ≠ 0 := by
    change inv3 (-T.1) ≠ 0 ↔ inv3 T.1 ≠ 0
    rw [inv3_neg]
    exact neg_ne_zero
  constructor
  · rintro ⟨hdet', hc⟩
    have hdet : T.1.det ≠ 0 := hdet_iff.1 hdet'
    refine ⟨hdet, ?_⟩
    rw [webClassOf_neg T.1 T.2 hdet] at hc
    have := congrArg WebClass.dual hc
    simpa using this
  · rintro ⟨hdet, hc⟩
    refine ⟨hdet_iff.2 hdet, ?_⟩
    rw [webClassOf_neg T.1 T.2 hdet, hc, WebClass.dual_dual]

section EnsembleSymmetry

theorem measure_classSet_eq_nonsingClassSet (μ : Measure Sym3)
    (hsing : μ singularSet = 0) (c : WebClass) :
    μ (classSet c) = μ (nonsingClassSet c) := by
  apply le_antisymm
  · calc μ (classSet c)
        ≤ μ (nonsingClassSet c ∪ singularSet) := by
          refine measure_mono fun T hT => ?_
          by_cases hdet : T.1.det = 0
          · exact Or.inr hdet
          · exact Or.inl ⟨hdet, hT⟩
      _ ≤ μ (nonsingClassSet c) + μ singularSet := measure_union_le _ _
      _ = μ (nonsingClassSet c) := by rw [hsing, add_zero]
  · exact measure_mono fun _ hT => hT.2

/-- **Sign-flip ensemble symmetry:** For any Borel measure `μ` on real symmetric `3 × 3`
deformation tensors that is invariant under negation `T ↦ -T` (as holds for every centred
symmetric Gaussian ensemble, including Doroshkevich 1970) and assigns zero measure to the
singular locus `{det T = 0}`, every class has the exact same measure as its dual class. -/
theorem measure_webClass_eq_dual (μ : Measure Sym3)
    (hneg : Measure.map (Neg.neg : Sym3 → Sym3) μ = μ)
    (hsing : μ singularSet = 0) (c : WebClass) :
    μ (classSet c) = μ (classSet c.dual) := by
  rw [measure_classSet_eq_nonsingClassSet μ hsing c,
    measure_classSet_eq_nonsingClassSet μ hsing c.dual]
  calc μ (nonsingClassSet c)
      = (Measure.map (Neg.neg : Sym3 → Sym3) μ) (nonsingClassSet c) := by rw [hneg]
    _ = μ ((Neg.neg : Sym3 → Sym3) ⁻¹' nonsingClassSet c) :=
        Measure.map_apply measurable_neg_sym3 (measurableSet_nonsingClassSet c)
    _ = μ (nonsingClassSet c.dual) := by rw [preimage_neg_nonsingClassSet]

/-- In any centred sign-flip-invariant non-degenerate ensemble, voids and nodes are equiprobable. -/
theorem measure_void_eq_node (μ : Measure Sym3)
    (hneg : Measure.map (Neg.neg : Sym3 → Sym3) μ = μ)
    (hsing : μ singularSet = 0) :
    μ (classSet .void) = μ (classSet .node) :=
  measure_webClass_eq_dual μ hneg hsing .void

/-- In any centred sign-flip-invariant non-degenerate ensemble, walls and filaments are equiprobable. -/
theorem measure_wall_eq_filament (μ : Measure Sym3)
    (hneg : Measure.map (Neg.neg : Sym3 → Sym3) μ = μ)
    (hsing : μ singularSet = 0) :
    μ (classSet .wall) = μ (classSet .filament) :=
  measure_webClass_eq_dual μ hneg hsing .wall

/-- The four morphology classes exhaust the total probability mass of a non-degenerate ensemble. -/
theorem measure_sum_all_classes (μ : Measure Sym3) [IsProbabilityMeasure μ]
    (hsing : μ singularSet = 0) :
    μ (classSet .void) + μ (classSet .wall) + μ (classSet .filament) + μ (classSet .node) = 1 := by
  rw [measure_classSet_eq_nonsingClassSet μ hsing .void,
    measure_classSet_eq_nonsingClassSet μ hsing .wall,
    measure_classSet_eq_nonsingClassSet μ hsing .filament,
    measure_classSet_eq_nonsingClassSet μ hsing .node]
  have hdisj : Pairwise (fun c₁ c₂ : WebClass => Disjoint (nonsingClassSet c₁) (nonsingClassSet c₂)) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro T h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have h12 : Disjoint (nonsingClassSet .void) (nonsingClassSet .wall) :=
    hdisj (by decide)
  have h12_3 : Disjoint (nonsingClassSet .void ∪ nonsingClassSet .wall) (nonsingClassSet .filament) :=
    Set.disjoint_union_left.2 ⟨hdisj (by decide), hdisj (by decide)⟩
  have h123_4 :
      Disjoint (nonsingClassSet .void ∪ nonsingClassSet .wall ∪ nonsingClassSet .filament)
        (nonsingClassSet .node) :=
    Set.disjoint_union_left.2
      ⟨Set.disjoint_union_left.2 ⟨hdisj (by decide), hdisj (by decide)⟩, hdisj (by decide)⟩
  have hunion :
      μ (nonsingClassSet .void) + μ (nonsingClassSet .wall) +
        μ (nonsingClassSet .filament) + μ (nonsingClassSet .node) =
      μ (nonsingClassSet .void ∪ nonsingClassSet .wall ∪
        nonsingClassSet .filament ∪ nonsingClassSet .node) := by
    rw [← measure_union h12 (measurableSet_nonsingClassSet .wall),
      ← measure_union h12_3 (measurableSet_nonsingClassSet .filament),
      ← measure_union h123_4 (measurableSet_nonsingClassSet .node)]
  rw [hunion]
  have hcompl :
      nonsingClassSet .void ∪ nonsingClassSet .wall ∪
        nonsingClassSet .filament ∪ nonsingClassSet .node = singularSetᶜ := by
    ext T
    simp only [Set.mem_union, nonsingClassSet, singularSet, Set.mem_compl_iff, Set.mem_setOf_eq]
    constructor
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hdet
      cases webClassOf T.1 T.2
      · exact Or.inl (Or.inl (Or.inl ⟨hdet, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hdet, rfl⟩))
      · exact Or.inl (Or.inr ⟨hdet, rfl⟩)
      · exact Or.inr ⟨hdet, rfl⟩
  rw [hcompl]
  have hsing_meas : MeasurableSet singularSet :=
    (isClosed_eq continuous_inv3_sym3 (continuous_const (y := (0 : ℝ)))).measurableSet
  rw [measure_compl hsing_meas (measure_ne_top μ _), measure_univ, hsing, tsub_zero]

/-- In any centred sign-flip-invariant non-degenerate probability ensemble, the probability
of voids plus walls is identically `1 / 2` (matching Doroshkevich's `8% + 42% = 50%`). -/
theorem measure_void_add_wall_eq_half (μ : Measure Sym3) [IsProbabilityMeasure μ]
    (hneg : Measure.map (Neg.neg : Sym3 → Sym3) μ = μ)
    (hsing : μ singularSet = 0) :
    μ (classSet .void) + μ (classSet .wall) = (1 : ENNReal) / 2 := by
  have hsum := measure_sum_all_classes μ hsing
  have hvn := measure_void_eq_node μ hneg hsing
  have hwf := measure_wall_eq_filament μ hneg hsing
  set s : ENNReal := μ (classSet .void) + μ (classSet .wall)
  have h2s : 2 * s = 1 := by
    calc 2 * s = s + s := two_mul s
      _ = (μ (classSet .void) + μ (classSet .wall)) +
            (μ (classSet .node) + μ (classSet .filament)) := by rw [← hvn, ← hwf]
      _ = μ (classSet .void) + μ (classSet .wall) +
            μ (classSet .filament) + μ (classSet .node) := by
          simp only [add_assoc, add_left_comm, add_comm]
      _ = 1 := hsum
  have hne0 : (2 : ENNReal) ≠ 0 := by norm_num
  have hnetop : (2 : ENNReal) ≠ ⊤ := by norm_num
  calc s = (2 : ENNReal)⁻¹ * (2 * s) := (ENNReal.inv_mul_cancel_left hne0 hnetop).symm
    _ = (2 : ENNReal)⁻¹ * 1 := by rw [h2s]
    _ = 1 / 2 := by rw [mul_one, one_div]

/-- Equivalently, in real-valued probabilities, `P(void) + P(wall) = 1 / 2`. -/
theorem measure_toReal_void_add_wall_eq_half (μ : Measure Sym3) [IsProbabilityMeasure μ]
    (hneg : Measure.map (Neg.neg : Sym3 → Sym3) μ = μ)
    (hsing : μ singularSet = 0) :
    (μ (classSet .void)).toReal + (μ (classSet .wall)).toReal = 1 / 2 := by
  have h := measure_void_add_wall_eq_half μ hneg hsing
  have hv_ne : μ (classSet .void) ≠ ⊤ := measure_ne_top μ _
  have hw_ne : μ (classSet .wall) ≠ ⊤ := measure_ne_top μ _
  calc (μ (classSet .void)).toReal + (μ (classSet .wall)).toReal
      = (μ (classSet .void) + μ (classSet .wall)).toReal :=
        (ENNReal.toReal_add hv_ne hw_ne).symm
    _ = ((1 : ENNReal) / 2).toReal := by rw [h]
    _ = 1 / 2 := by rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

end EnsembleSymmetry

end Unification.CosmicWebAlphabet

#print axioms Unification.CosmicWebAlphabet.WebClass.ofCollapsedAxes_collapsedAxes
#print axioms Unification.CosmicWebAlphabet.WebClass.collapsedAxes_ofCollapsedAxes
#print axioms Unification.CosmicWebAlphabet.WebClass.card_webClass
#print axioms Unification.CosmicWebAlphabet.WebClass.dual_dual
#print axioms Unification.CosmicWebAlphabet.WebClass.dual_collapsedAxes_val
#print axioms Unification.CosmicWebAlphabet.isHermitian_of_isSymm
#print axioms Unification.CosmicWebAlphabet.webClassOf_collapsedAxes
#print axioms Unification.CosmicWebAlphabet.collapsedAxes_eq_iff_webClass_eq
#print axioms Unification.CosmicWebAlphabet.webClassOf_eq_iff
#print axioms Unification.CosmicWebAlphabet.existsUnique_webClass
#print axioms Unification.CosmicWebAlphabet.inv1_eq_sum_eigenvalues
#print axioms Unification.CosmicWebAlphabet.trace_sq_eq_sum_sq_eigenvalues
#print axioms Unification.CosmicWebAlphabet.inv2_eq_elem_symm2
#print axioms Unification.CosmicWebAlphabet.inv3_eq_prod_eigenvalues
#print axioms Unification.CosmicWebAlphabet.webClass_iff_invariants
#print axioms Unification.CosmicWebAlphabet.node_trace_pos
#print axioms Unification.CosmicWebAlphabet.void_trace_neg
#print axioms Unification.CosmicWebAlphabet.void_trace_nonpos
#print axioms Unification.CosmicWebAlphabet.exists_deformation_of_webClass
#print axioms Unification.CosmicWebAlphabet.webClassOf_conj_orthogonal
#print axioms Unification.CosmicWebAlphabet.inv1_neg
#print axioms Unification.CosmicWebAlphabet.inv2_neg
#print axioms Unification.CosmicWebAlphabet.inv3_neg
#print axioms Unification.CosmicWebAlphabet.webClassOf_neg
#print axioms Unification.CosmicWebAlphabet.collapsedAxesCount_neg_val
#print axioms Unification.CosmicWebAlphabet.neg_val
#print axioms Unification.CosmicWebAlphabet.neg_neg_sym3
#print axioms Unification.CosmicWebAlphabet.continuous_neg_sym3
#print axioms Unification.CosmicWebAlphabet.measurable_neg_sym3
#print axioms Unification.CosmicWebAlphabet.isOpen_nonsingClassSet
#print axioms Unification.CosmicWebAlphabet.measurableSet_nonsingClassSet
#print axioms Unification.CosmicWebAlphabet.preimage_neg_nonsingClassSet
#print axioms Unification.CosmicWebAlphabet.measure_classSet_eq_nonsingClassSet
#print axioms Unification.CosmicWebAlphabet.measure_webClass_eq_dual
#print axioms Unification.CosmicWebAlphabet.measure_void_eq_node
#print axioms Unification.CosmicWebAlphabet.measure_wall_eq_filament
#print axioms Unification.CosmicWebAlphabet.measure_sum_all_classes
#print axioms Unification.CosmicWebAlphabet.measure_void_add_wall_eq_half
#print axioms Unification.CosmicWebAlphabet.measure_toReal_void_add_wall_eq_half
