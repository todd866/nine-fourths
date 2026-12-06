import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NeuroImaging.Ontology

/-!
# Astrocytic Syncytium: Weighted Graph Laplacian, Slow Modes, and the Li–Rinzel `IP₃/Ca²⁺` Model

This module formalizes a gap-junction-coupled astrocytic syncytium as diffusion on a finite
weighted graph, proves symmetry, positive semidefiniteness, Rayleigh-quotient and full
eigenvalue monotonicity in gap-junction edge weights (via Courant–Fischer / Weyl subspace
intersection), proves that `k` connected syncytial components yield exact `k`-dimensional zero
modes (`ker L`), and states the minimal Li–Rinzel (1994) `IP₃/Ca²⁺` intracellular oscillator
model.

## Ontology reading

* **Spatially extended slow whole:** gap-junction coupling locks astrocytes into shared slow
  diffusive eigenmodes governed by the weighted Laplacian `L`. Strengthening connexin gap
  junctions (`w₁ ≤ w₂`) raises every Laplacian eigenvalue (`laplacian_eigenvalues_mono`),
  tightening syncytial coherence; cutting gap junctions splits connected components and creates
  additional zero modes (`finrank_ker_laplacian_eq_card_components`).
* **Coarse voxel registration:** recording only the spatial mean of an astrocytic syncytium
  (e.g., a single BOLD voxel average) is a `NeuroImaging.Ontology.ImageRegistration`
  (`Unification.Registration.RecordMap`) that discards all mean-zero internal syncytial modes
  (`syncytium_mean_record_discards_internal_modes`; see
  `NeuroImaging.Ontology.Conjecture_BOLDFilteredRecord`).

## Standard sources (verified)

* C. Giaume, A. Koulakoff, L. Roux, D. Holcman, and N. Rouach (2010), *Astroglial networks:
  a step further in neuroglial and gliovascular interactions*,
  Nature Reviews Neuroscience 11:87–99, DOI `10.1038/nrn2757`.
* A. Verkhratsky and M. Nedergaard (2018), *Physiology of astroglia*,
  Physiological Reviews 98:239–389, DOI `10.1152/physrev.00042.2016`.
* Y.-X. Li and J. Rinzel (1994), *Equations for InsP₃ receptor-mediated [Ca²⁺]ᵢ oscillations
  derived from a detailed kinetic model: a Hodgkin–Huxley like formalism*,
  Journal of Theoretical Biology 166:461–473, DOI `10.1006/jtbi.1994.1041`.
-/

namespace NeuroImaging.Bio.Astrocyte

open Matrix SimpleGraph Module Submodule
open scoped BigOperators InnerProductSpace
open NeuroImaging.Ontology

/-! ### 1. Gap-junction-coupled astrocytic syncytium and weighted graph Laplacian -/

/-- A finite astrocytic syncytium with symmetric nonnegative gap-junction coupling weights
`w i j ≥ 0` (`w i i = 0`). -/
structure SyncytiumGraph (V : Type*) [Fintype V] [DecidableEq V] where
  w : V → V → ℝ
  w_symm : ∀ i j, w i j = w j i
  w_nonneg : ∀ i j, 0 ≤ w i j
  w_diag : ∀ i, w i i = 0

namespace SyncytiumGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted vertex degree `d_i = ∑_j w_{ij}` (total gap-junction conductance at cell `i`). -/
def degree (G : SyncytiumGraph V) (i : V) : ℝ :=
  ∑ j : V, G.w i j

/-- Weighted graph Laplacian `(L)_{ij} = d_i` if `i = j`, else `-w_{ij}`. -/
def laplacian (G : SyncytiumGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j => if i = j then G.degree i else -G.w i j

/-- Action of the weighted Laplacian on a syncytial state vector `x : V → ℝ`:
`(L x)_i = ∑_j w_{ij} (x_i - x_j)` (discrete diffusive outflow at astrocyte `i`). -/
theorem laplacian_mulVec_apply (G : SyncytiumGraph V) (x : V → ℝ) (i : V) :
    (G.laplacian *ᵥ x) i = ∑ j : V, G.w i j * (x i - x j) := by
  simp only [Matrix.mulVec, dotProduct, laplacian, Matrix.of_apply, degree]
  have hsplit : ∑ j : V, (if i = j then ∑ k : V, G.w i k else -G.w i j) * x j =
      (∑ k : V, G.w i k) * x i - ∑ j ∈ Finset.univ.erase i, G.w i j * x j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        (if i = j then ∑ k : V, G.w i k else -G.w i j) * x j =
        -(∑ j ∈ Finset.univ.erase i, G.w i j * x j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [hne]
    rw [hrest]
    ring
  rw [hsplit]
  have hdiag : ∑ j : V, G.w i j * x j = ∑ j ∈ Finset.univ.erase i, G.w i j * x j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), G.w_diag i, zero_mul, zero_add]
  rw [← hdiag, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- The weighted Laplacian is symmetric (`Lᵀ = L`). -/
theorem laplacian_isSymm (G : SyncytiumGraph V) : G.laplacian.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, laplacian, Matrix.of_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', G.w_symm j i]

/-- Over `ℝ`, symmetry gives `Matrix.IsHermitian`. -/
theorem laplacian_isHermitian (G : SyncytiumGraph V) : G.laplacian.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, G.laplacian_isSymm.apply]

/-- **Dirichlet quadratic form identity:**
`xᵀ L x = (1 / 2) ∑_i ∑_j w_{ij} (x_i - x_j)²`. -/
theorem laplacian_quadForm (G : SyncytiumGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.w i j * (x i - x j) ^ 2 := by
  have h1 : x ⬝ᵥ (G.laplacian *ᵥ x) = ∑ i : V, ∑ j : V, G.w i j * x i * (x i - x j) := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [G.laplacian_mulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : x ⬝ᵥ (G.laplacian *ᵥ x) = ∑ i : V, ∑ j : V, G.w i j * x j * (x j - x i) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.w_symm j i]
  have hsum : 2 * (x ⬝ᵥ (G.laplacian *ᵥ x)) = ∑ i : V, ∑ j : V, G.w i j * (x i - x j) ^ 2 := by
    calc
      2 * (x ⬝ᵥ (G.laplacian *ᵥ x))
        = (∑ i : V, ∑ j : V, G.w i j * x i * (x i - x j)) +
            (∑ i : V, ∑ j : V, G.w i j * x j * (x j - x i)) := by linarith [h1, h2]
      _ = ∑ i : V, ∑ j : V,
            (G.w i j * x i * (x i - x j) + G.w i j * x j * (x j - x i)) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : V, ∑ j : V, G.w i j * (x i - x j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Nonnegativity of the Dirichlet form: `0 ≤ xᵀ L x`. -/
theorem laplacian_quadForm_nonneg (G : SyncytiumGraph V) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.laplacian *ᵥ x) := by
  rw [G.laplacian_quadForm]
  have hsum : 0 ≤ ∑ i : V, ∑ j : V, G.w i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (G.w_nonneg i j) (sq_nonneg _)
  linarith

/-- The weighted Laplacian is positive semidefinite. -/
theorem laplacian_posSemidef (G : SyncytiumGraph V) : G.laplacian.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg G.laplacian_isHermitian fun x => ?_
  simpa using G.laplacian_quadForm_nonneg x

/-- **Rayleigh-quotient monotonicity in edge weights:** increasing gap-junction conductances
(`G₁.w ≤ G₂.w`) never decreases `xᵀ L x` for any state vector `x`. -/
theorem laplacian_quadForm_mono {G₁ G₂ : SyncytiumGraph V}
    (hle : ∀ i j, G₁.w i j ≤ G₂.w i j) (x : V → ℝ) :
    x ⬝ᵥ (G₁.laplacian *ᵥ x) ≤ x ⬝ᵥ (G₂.laplacian *ᵥ x) := by
  rw [G₁.laplacian_quadForm, G₂.laplacian_quadForm]
  have hsum : ∑ i : V, ∑ j : V, G₁.w i j * (x i - x j) ^ 2 ≤
      ∑ i : V, ∑ j : V, G₂.w i j * (x i - x j) ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hle i j) (sq_nonneg _)
  linarith

/-! ### 2. Eigenvalue monotonicity in edge weights (Courant–Fischer / Weyl subspace proof) -/

/-- General Rayleigh-quotient comparison implies sorted eigenvalue monotonicity for any two
real symmetric matrices `A, B`: if `xᵀ A x ≤ xᵀ B x` for all `x`, then
`hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k` for every index `k : Fin (Fintype.card V)`. -/
theorem symmetric_eigenvalues₀_mono {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ x : V → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x))
    (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  let d := Fintype.card V
  have hsymA : (Matrix.toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB : (Matrix.toEuclideanLin B).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  let bA : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ V) :=
    hsymA.eigenvectorBasis finrank_euclideanSpace
  let bB : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ V) :=
    hsymB.eigenvectorBasis finrank_euclideanSpace
  have hbA_eig : ∀ i : Fin d, A *ᵥ (bA i).ofLp = (hA.eigenvalues₀ i) • (bA i).ofLp := by
    intro i
    have h := hsymA.apply_eigenvectorBasis finrank_euclideanSpace i
    simpa only [bA, Matrix.IsHermitian.eigenvalues₀, Matrix.toLpLin_apply,
      WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq] using congrArg WithLp.ofLp h
  have hbB_eig : ∀ j : Fin d, B *ᵥ (bB j).ofLp = (hB.eigenvalues₀ j) • (bB j).ofLp := by
    intro j
    have h := hsymB.apply_eigenvectorBasis finrank_euclideanSpace j
    simpa only [bB, Matrix.IsHermitian.eigenvalues₀, Matrix.toLpLin_apply,
      WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq] using congrArg WithLp.ofLp h
  let S_A : Set (EuclideanSpace ℝ V) := Set.range (fun i : {i : Fin d // i ≤ k} => bA i.val)
  let S_B : Set (EuclideanSpace ℝ V) := Set.range (fun j : {j : Fin d // k ≤ j} => bB j.val)
  let U : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ S_A
  let W : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ S_B
  have hlinA : LinearIndependent ℝ (fun i : {i : Fin d // i ≤ k} => bA i.val) :=
    bA.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hlinB : LinearIndependent ℝ (fun j : {j : Fin d // k ≤ j} => bB j.val) :=
    bB.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hdimU : Module.finrank ℝ U = Fintype.card {i : Fin d // i ≤ k} := by
    simpa [U, S_A] using finrank_span_eq_card hlinA
  have hdimW : Module.finrank ℝ W = Fintype.card {j : Fin d // k ≤ j} := by
    simpa [W, S_B] using finrank_span_eq_card hlinB
  have hcardU : Fintype.card {i : Fin d // i ≤ k} = k.val + 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun i : Fin d => i ≤ k)) = Finset.Iic k := by
      ext i; simp
    rw [hfilt, Fin.card_Iic]
  have hcardW : Fintype.card {j : Fin d // k ≤ j} = d - k.val := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun j : Fin d => k ≤ j)) = Finset.Ici k := by
      ext j; simp
    rw [hfilt, Fin.card_Ici]
  have hdim_inf : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ V)) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hsup : Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ V)) ≤ d := by
      have := Submodule.finrank_le (U ⊔ W)
      simpa [finrank_euclideanSpace, d] using this
    rw [hdimU, hdimW, hcardU, hcardW] at hsum
    omega
  obtain ⟨⟨x, hxUW⟩, hxne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim_inf
  have hx0 : x ≠ 0 := fun h => hxne (Subtype.ext h)
  have hxU : x ∈ U := hxUW.1
  have hxW : x ∈ W := hxUW.2
  have hnorm_pos : 0 < ∑ i : Fin d, ⟪bA i, x⟫_ℝ ^ 2 := by
    have hparseval : ∑ i : Fin d, ⟪bA i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using bA.sum_sq_norm_inner_right x
    rw [hparseval]
    exact pow_pos (norm_pos_iff.mpr hx0) 2
  have hparsevalB : ∑ j : Fin d, ⟪bB j, x⟫_ℝ ^ 2 = ∑ i : Fin d, ⟪bA i, x⟫_ℝ ^ 2 := by
    have h1 : ∑ j : Fin d, ⟪bB j, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using bB.sum_sq_norm_inner_right x
    have h2 : ∑ i : Fin d, ⟪bA i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using bA.sum_sq_norm_inner_right x
    rw [h1, h2]
  have hquad : ∀ (M : Matrix V V ℝ) (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ V))
      (lam : Fin d → ℝ),
      (∀ i, M *ᵥ (b i).ofLp = (lam i) • (b i).ofLp) →
      x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = ∑ i : Fin d, lam i * ⟪b i, x⟫_ℝ ^ 2 := by
    intro M b lam heig
    have hx_exp : x = ∑ i : Fin d, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
    have hMx : M *ᵥ x.ofLp = (∑ i : Fin d, (⟪b i, x⟫_ℝ * lam i) • b i).ofLp := by
      have h1 : x.ofLp = ∑ i : Fin d, ⟪b i, x⟫_ℝ • (b i).ofLp := by
        simpa using congrArg WithLp.ofLp hx_exp
      rw [h1, Matrix.mulVec_sum]
      have hterm : ∀ i : Fin d, M *ᵥ (⟪b i, x⟫_ℝ • (b i).ofLp) =
          (⟪b i, x⟫_ℝ * lam i) • (b i).ofLp := by
        intro i
        rw [Matrix.mulVec_smul, heig i, smul_smul]
      simp_rw [hterm]
      simp
    rw [hMx]
    have hdot : x.ofLp ⬝ᵥ (∑ i : Fin d, (⟪b i, x⟫_ℝ * lam i) • b i).ofLp =
        ⟪x, ∑ i : Fin d, (⟪b i, x⟫_ℝ * lam i) • b i⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp
    rw [hdot, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm]
    ring
  have hA_ge : hA.eigenvalues₀ k * (∑ i : Fin d, ⟪bA i, x⟫_ℝ ^ 2) ≤ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [hquad A bA hA.eigenvalues₀ hbA_eig, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hik : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hik) (sq_nonneg _)
    · have horth : ⟪bA i, x⟫_ℝ = 0 := by
        refine Submodule.span_induction (p := fun y _ => ⟪bA i, y⟫_ℝ = 0) ?_ ?_ ?_ ?_ hxU
        · rintro _ ⟨⟨i', hi'⟩, rfl⟩
          have hne : i ≠ i' := fun h => hik (h ▸ hi')
          exact bA.orthonormal.2 hne
        · simp
        · intro y z _ _ hy hz; rw [inner_add_right, hy, hz, add_zero]
        · intro c y _ hy; rw [inner_smul_right, hy, mul_zero]
      simp [horth]
  have hB_le : x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) ≤ hB.eigenvalues₀ k * (∑ j : Fin d, ⟪bB j, x⟫_ℝ ^ 2) := by
    rw [hquad B bB hB.eigenvalues₀ hbB_eig, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hkj : k ≤ j
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hkj) (sq_nonneg _)
    · have horth : ⟪bB j, x⟫_ℝ = 0 := by
        refine Submodule.span_induction (p := fun y _ => ⟪bB j, y⟫_ℝ = 0) ?_ ?_ ?_ ?_ hxW
        · rintro _ ⟨⟨j', hj'⟩, rfl⟩
          have hne : j ≠ j' := fun h => hkj (h ▸ hj')
          exact bB.orthonormal.2 hne
        · simp
        · intro y z _ _ hy hz; rw [inner_add_right, hy, hz, add_zero]
        · intro c y _ hy; rw [inner_smul_right, hy, mul_zero]
      simp [horth]
  have hmid := hle x.ofLp
  rw [hparsevalB] at hB_le
  have hprod : hA.eigenvalues₀ k * (∑ i : Fin d, ⟪bA i, x⟫_ℝ ^ 2) ≤
      hB.eigenvalues₀ k * (∑ i : Fin d, ⟪bA i, x⟫_ℝ ^ 2) :=
    le_trans hA_ge (le_trans hmid hB_le)
  exact le_of_mul_le_mul_right hprod hnorm_pos

/-- **Laplacian eigenvalue monotonicity in gap-junction edge weights:**
increasing any subset of gap-junction weights (`∀ i j, G₁.w i j ≤ G₂.w i j`) monotonically
increases every sorted eigenvalue `λ_k(G₁) ≤ λ_k(G₂)`. -/
theorem laplacian_eigenvalues_mono {G₁ G₂ : SyncytiumGraph V}
    (hle : ∀ i j, G₁.w i j ≤ G₂.w i j) (k : Fin (Fintype.card V)) :
    G₁.laplacian_isHermitian.eigenvalues₀ k ≤ G₂.laplacian_isHermitian.eigenvalues₀ k :=
  symmetric_eigenvalues₀_mono G₁.laplacian_isHermitian G₂.laplacian_isHermitian
    (laplacian_quadForm_mono hle) k

/-- Every eigenvalue of the weighted syncytium Laplacian is nonnegative (diffusion is dissipative). -/
theorem laplacian_eigenvalues_nonneg (G : SyncytiumGraph V) (k : Fin (Fintype.card V)) :
    0 ≤ G.laplacian_isHermitian.eigenvalues₀ k := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h := G.laplacian_posSemidef.eigenvalues_nonneg (e k)
  simpa [Matrix.IsHermitian.eigenvalues, e] using h

/-! ### 3. Connected components and exact zero-mode multiplicity -/

/-- Support simple graph of a weighted astrocytic syncytium: two cells are adjacent iff their
gap-junction conductance is strictly positive (`0 < G.w i j`). -/
def supportGraph (G : SyncytiumGraph V) : SimpleGraph V where
  Adj i j := 0 < G.w i j
  symm := ⟨fun _ _ h => by rwa [G.w_symm]⟩
  loopless := ⟨fun i h => by rw [G.w_diag i] at h; exact lt_irrefl 0 h⟩

/-- A vector `x` lies in `ker(L)` iff it is constant across every positive-weight gap junction. -/
theorem mulVec_eq_zero_iff_locally_constant (G : SyncytiumGraph V) (x : V → ℝ) :
    G.laplacian *ᵥ x = 0 ↔ ∀ i j, G.supportGraph.Adj i j → x i = x j := by
  constructor
  · intro hker i j hadj
    have hq : x ⬝ᵥ (G.laplacian *ᵥ x) = 0 := by rw [hker, dotProduct_zero]
    rw [G.laplacian_quadForm] at hq
    have hsum0 : ∑ a : V, ∑ b : V, G.w a b * (x a - x b) ^ 2 = 0 := by linarith
    have hnn_outer : ∀ a ∈ (Finset.univ : Finset V),
        0 ≤ ∑ b : V, G.w a b * (x a - x b) ^ 2 := fun a _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (G.w_nonneg a b) (sq_nonneg _)
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_outer).mp hsum0 i (Finset.mem_univ i)
    have hnn_inner : ∀ b ∈ (Finset.univ : Finset V),
        0 ≤ G.w i b * (x i - x b) ^ 2 := fun b _ =>
      mul_nonneg (G.w_nonneg i b) (sq_nonneg _)
    have hentry0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp hrow0 j (Finset.mem_univ j)
    have hpos : 0 < G.w i j := hadj
    have hsq0 : (x i - x j) ^ 2 = 0 := (mul_eq_zero.mp hentry0).resolve_left hpos.ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro hconst
    ext i
    rw [G.laplacian_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_eq_of_le (G.w_nonneg i j) with hpos | hzero
    · rw [hconst i j hpos, sub_self, mul_zero]
    · rw [← hzero, zero_mul]

/-- Local constancy along edges is equivalent to constancy on every reachable component. -/
theorem locally_constant_iff_reachable (G : SyncytiumGraph V) (x : V → ℝ) :
    (∀ i j, G.supportGraph.Adj i j → x i = x j) ↔
      ∀ i j, G.supportGraph.Reachable i j → x i = x j := by
  constructor
  · intro h i j hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => rfl
    | @cons u v w huv _ ih => exact (h u v huv).trans ih
  · intro h i j hadj
    exact h i j hadj.reachable

/-- **Exact zero-mode count (`k` connected syncytial components give `k` zero modes):**
the dimension of `ker(G.laplacian)` equals the number of connected components of
`G.supportGraph`. -/
theorem finrank_ker_laplacian_eq_card_components (G : SyncytiumGraph V)
    [Fintype G.supportGraph.ConnectedComponent] :
    Module.finrank ℝ (LinearMap.ker G.laplacian.mulVecLin) =
      Fintype.card G.supportGraph.ConnectedComponent := by
  let φ : (G.supportGraph.ConnectedComponent → ℝ) ≃ₗ[ℝ]
      LinearMap.ker G.laplacian.mulVecLin :=
    { toFun := fun f =>
        ⟨fun i => f (G.supportGraph.connectedComponentMk i), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, G.mulVec_eq_zero_iff_locally_constant]
          intro i j hadj
          exact congrArg f (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)⟩
      invFun := fun ⟨x, hx⟩ c =>
        SimpleGraph.ConnectedComponent.lift x (fun i j hwalk _ => by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, G.mulVec_eq_zero_iff_locally_constant,
            G.locally_constant_iff_reachable] at hx
          exact hx i j ⟨hwalk⟩) c
      left_inv := fun f => by
        funext c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ i => rfl
      right_inv := fun ⟨x, hx⟩ => by
        ext i
        rfl
      map_add' := fun f g => by ext i; rfl
      map_smul' := fun r f => by ext i; rfl }
  rw [← φ.finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Constant syncytial modes always lie in the Laplacian kernel (zero decay rate). -/
theorem const_mem_ker_laplacian (G : SyncytiumGraph V) (c : ℝ) :
    G.laplacian *ᵥ (fun _ => c) = 0 := by
  rw [G.mulVec_eq_zero_iff_locally_constant]
  intro _ _ _
  rfl

end SyncytiumGraph

/-- Computable rational weighted graph Laplacian for golden-vector checks. -/
def laplacianQ {n : ℕ} (w : Fin n → Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if i = j then ∑ k : Fin n, w i k else -w i j

/-- Computable rational Dirichlet quadratic form `xᵀ L x`. -/
def quadFormQ {n : ℕ} (w : Fin n → Fin n → ℚ) (x : Fin n → ℚ) : ℚ :=
  dotProduct x (laplacianQ w *ᵥ x)

theorem laplacianQ_cast {n : ℕ} (w : Fin n → Fin n → ℚ)
    (hsymm : ∀ i j, w i j = w j i) (hnn : ∀ i j, 0 ≤ w i j) (hdiag : ∀ i, w i i = 0)
    (i j : Fin n) :
    let G : SyncytiumGraph (Fin n) :=
      { w := fun a b => (w a b : ℝ)
        w_symm := fun a b => by exact_mod_cast hsymm a b
        w_nonneg := fun a b => by exact_mod_cast hnn a b
        w_diag := fun a => by exact_mod_cast hdiag a }
    ((laplacianQ w i j : ℚ) : ℝ) = G.laplacian i j := by
  intro G
  simp only [laplacianQ, SyncytiumGraph.laplacian, SyncytiumGraph.degree, Matrix.of_apply, G]
  split_ifs <;> simp

/-! ### 4. Minimal `IP₃ / Ca²⁺` intracellular oscillator model (Li & Rinzel 1994) -/

/-- Parameters of the minimal 2D Li–Rinzel (1994) reduction of the De Young–Keizer `IP₃`
receptor `Ca²⁺` dynamics (DOI `10.1006/jtbi.1994.1041`). -/
structure LiRinzelParams where
  /-- Ratio of ER to cytosolic volume `c₁ > 0`. -/
  c₁ : ℝ
  c₁_pos : 0 < c₁
  /-- Total cellular calcium `c₀ > 0` (conserved in closed-cell approximation). -/
  c₀ : ℝ
  c₀_pos : 0 < c₀
  /-- Maximal `IP₃R` channel flux rate `v₁ > 0`. -/
  v₁ : ℝ
  v₁_pos : 0 < v₁
  /-- ER leak rate constant `v₂ > 0`. -/
  v₂ : ℝ
  v₂_pos : 0 < v₂
  /-- Maximal SERCA pump uptake rate `v₃ > 0`. -/
  v₃ : ℝ
  v₃_pos : 0 < v₃
  /-- SERCA pump half-activation constant `k₃ > 0`. -/
  k₃ : ℝ
  k₃_pos : 0 < k₃
  /-- `IP₃` binding dissociation constant `d₁ > 0`. -/
  d₁ : ℝ
  d₁_pos : 0 < d₁
  /-- `Ca²⁺` inactivation dissociation constant `d₂ > 0`. -/
  d₂ : ℝ
  d₂_pos : 0 < d₂
  /-- `IP₃` binding dissociation constant (inhibited state) `d₃ > 0`. -/
  d₃ : ℝ
  d₃_pos : 0 < d₃
  /-- `Ca²⁺` activation dissociation constant `d₅ > 0`. -/
  d₅ : ℝ
  d₅_pos : 0 < d₅
  /-- Inactivation rate scale `a₂ > 0`. -/
  a₂ : ℝ
  a₂_pos : 0 < a₂

namespace LiRinzelParams

/-- ER calcium concentration determined by total calcium conservation `c + c₁ c_ER = c₀`. -/
noncomputable def cER (p : LiRinzelParams) (c : ℝ) : ℝ :=
  (p.c₀ - c) / p.c₁

/-- Closed-cell total calcium conservation identity `c + c₁ c_ER(c) = c₀`. -/
theorem total_calcium_conserved (p : LiRinzelParams) (c : ℝ) :
    c + p.c₁ * p.cER c = p.c₀ := by
  unfold cER
  field_simp [p.c₁_pos.ne']
  ring

/-- Fast `IP₃` activation gating variable `m_∞(IP₃) = IP₃ / (IP₃ + d₁)`. -/
noncomputable def mInf (p : LiRinzelParams) (ip3 : ℝ) : ℝ :=
  ip3 / (ip3 + p.d₁)

/-- Fast `Ca²⁺` activation gating variable `n_∞(c) = c / (c + d₅)`. -/
noncomputable def nInf (p : LiRinzelParams) (c : ℝ) : ℝ :=
  c / (c + p.d₅)

/-- Auxiliary dissociation function `Q₂(IP₃) = d₂ (IP₃ + d₁) / (IP₃ + d₃)`. -/
noncomputable def Q2 (p : LiRinzelParams) (ip3 : ℝ) : ℝ :=
  p.d₂ * (ip3 + p.d₁) / (ip3 + p.d₃)

/-- Steady-state inactivation gate `h_∞(IP₃, c) = Q₂(IP₃) / (Q₂(IP₃) + c)`. -/
noncomputable def hInf (p : LiRinzelParams) (ip3 c : ℝ) : ℝ :=
  p.Q2 ip3 / (p.Q2 ip3 + c)

/-- Inactivation relaxation rate `1 / τ_h(IP₃, c) = a₂ (Q₂(IP₃) + c)`. -/
noncomputable def invTauH (p : LiRinzelParams) (ip3 c : ℝ) : ℝ :=
  p.a₂ * (p.Q2 ip3 + c)

/-- `IP₃R` channel release flux `J_channel = c₁ v₁ m_∞³ n_∞³ h³ (c_ER - c)`. -/
noncomputable def jChannel (p : LiRinzelParams) (ip3 c h : ℝ) : ℝ :=
  p.c₁ * p.v₁ * (p.mInf ip3) ^ 3 * (p.nInf c) ^ 3 * h ^ 3 * (p.cER c - c)

/-- Passive ER calcium leak flux `J_leak = c₁ v₂ (c_ER - c)`. -/
noncomputable def jLeak (p : LiRinzelParams) (c : ℝ) : ℝ :=
  p.c₁ * p.v₂ * (p.cER c - c)

/-- SERCA pump uptake flux `J_pump = v₃ c² / (k₃² + c²)`. -/
noncomputable def jPump (p : LiRinzelParams) (c : ℝ) : ℝ :=
  p.v₃ * c ^ 2 / (p.k₃ ^ 2 + c ^ 2)

/-- Cytosolic `Ca²⁺` ODE right-hand side `dc/dt = J_channel + J_leak - J_pump`
(Li & Rinzel 1994). -/
noncomputable def dcdt (p : LiRinzelParams) (ip3 c h : ℝ) : ℝ :=
  p.jChannel ip3 c h + p.jLeak c - p.jPump c

/-- Slow inactivation gate ODE right-hand side `dh/dt = (h_∞ - h) / τ_h`. -/
noncomputable def dhdt (p : LiRinzelParams) (ip3 c h : ℝ) : ℝ :=
  p.invTauH ip3 c * (p.hInf ip3 c - h)

/-- Both fast activation gates `m_∞` and `n_∞` lie in `[0, 1)` for nonnegative inputs. -/
theorem gates_bounds (p : LiRinzelParams) {ip3 c : ℝ} (hip : 0 ≤ ip3) (hc : 0 ≤ c) :
    (0 ≤ p.mInf ip3 ∧ p.mInf ip3 < 1) ∧ (0 ≤ p.nInf c ∧ p.nInf c < 1) := by
  have hd1 : 0 < ip3 + p.d₁ := by linarith [p.d₁_pos]
  have hd5 : 0 < c + p.d₅ := by linarith [p.d₅_pos]
  unfold mInf nInf
  exact ⟨⟨div_nonneg hip hd1.le, (div_lt_one hd1).mpr (by linarith [p.d₁_pos])⟩,
    ⟨div_nonneg hc hd5.le, (div_lt_one hd5).mpr (by linarith [p.d₅_pos])⟩⟩

/-- SERCA pump uptake is nonnegative and bounded strictly below `v₃`. -/
theorem jPump_bounds (p : LiRinzelParams) (c : ℝ) :
    0 ≤ p.jPump c ∧ p.jPump c < p.v₃ := by
  have hden : 0 < p.k₃ ^ 2 + c ^ 2 := by positivity [p.k₃_pos]
  unfold jPump
  refine ⟨div_nonneg (mul_nonneg p.v₃_pos.le (sq_nonneg c)) hden.le, ?_⟩
  rw [div_lt_iff₀ hden]
  have hk : 0 < p.k₃ ^ 2 := pow_pos p.k₃_pos 2
  nlinarith [p.v₃_pos]

end LiRinzelParams

/-! ### 5. Ontology reading: coarse voxel average discards internal syncytial modes -/

/-- Coarse voxel readout assigning a syncytial state vector `x : Fin n → ℝ` (`n ≥ 1`) to its
single spatial mean record cell via `NeuroImaging.Ontology.ImageRegistration`
(`Unification.Registration.RecordMap`). -/
noncomputable def syncytiumMeanRecordMap (n : ℕ) : ImageRegistration (Fin n → ℝ) ℝ where
  toRecord x := {(∑ i : Fin n, x i) / (n : ℝ)}

/-- **Coarse syncytial registration discards internal anti-symmetric modes:**
for any `n ≥ 2` and any syncytial state `x`, adding a mean-zero internal mode `δ`
(`δ 0 = 1`, `δ 1 = -1`, `0` elsewhere) produces a strictly distinct syncytial state with
the exact same coarse mean record. -/
theorem syncytium_mean_record_discards_internal_modes {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let δ : Fin n → ℝ := fun i => if i = i0 then 1 else if i = i1 then -1 else 0
    x ≠ (fun i => x i + δ i) ∧
      (syncytiumMeanRecordMap n).toRecord x =
        (syncytiumMeanRecordMap n).toRecord (fun i => x i + δ i) := by
  intro i0 i1 δ
  have hne01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  constructor
  · intro h
    have h0 := congrFun h i0
    simp [δ] at h0
  · show ({(∑ i : Fin n, x i) / (n : ℝ)} : Finset ℝ) =
        {(∑ i : Fin n, (x i + δ i)) / (n : ℝ)}
    congr 1
    congr 1
    have hsum_delta : ∑ i : Fin n, δ i = 0 := by
      have h1 : ∑ i : Fin n, (if i = i0 then (1 : ℝ) else 0) = 1 := by simp
      have h2 : ∑ i : Fin n, (if i = i1 then (-1 : ℝ) else 0) = -1 := by simp
      have hsplit : ∀ i : Fin n,
          δ i = (if i = i0 then (1 : ℝ) else 0) + (if i = i1 then (-1 : ℝ) else 0) := by
        intro i
        by_cases h0 : i = i0
        · subst h0; simp [δ, hne01]
        · by_cases h1' : i = i1
          · subst h1'; simp [δ, h0]
          · simp [δ, h0, h1']
      simp_rw [hsplit, Finset.sum_add_distrib, h1, h2]
      ring
    rw [Finset.sum_add_distrib, hsum_delta, add_zero]

end NeuroImaging.Bio.Astrocyte

#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_mulVec_apply
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_isSymm
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_isHermitian
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_quadForm
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_quadForm_nonneg
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_posSemidef
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_quadForm_mono
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.symmetric_eigenvalues₀_mono
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_eigenvalues_mono
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.laplacian_eigenvalues_nonneg
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.mulVec_eq_zero_iff_locally_constant
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.locally_constant_iff_reachable
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.finrank_ker_laplacian_eq_card_components
#print axioms NeuroImaging.Bio.Astrocyte.SyncytiumGraph.const_mem_ker_laplacian
#print axioms NeuroImaging.Bio.Astrocyte.laplacianQ_cast
#print axioms NeuroImaging.Bio.Astrocyte.LiRinzelParams.total_calcium_conserved
#print axioms NeuroImaging.Bio.Astrocyte.LiRinzelParams.gates_bounds
#print axioms NeuroImaging.Bio.Astrocyte.LiRinzelParams.jPump_bounds
#print axioms NeuroImaging.Bio.Astrocyte.syncytium_mean_record_discards_internal_modes
