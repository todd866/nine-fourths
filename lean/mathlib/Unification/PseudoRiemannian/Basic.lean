import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Pseudo-Riemannian metrics

A pseudo-Riemannian metric on a smooth manifold is a smooth section of symmetric nondegenerate
bilinear forms on the tangent spaces. Mathlib's Riemannian metric is the positive-definite special
case: its fibres carry `InnerProductSpace`, and the musical isomorphism is Riesz. Here the form is
only required to be symmetric and nondegenerate, so the musical isomorphism is
`LinearMap.BilinForm.toDual`.

The index at `x` is the number of negative directions of `g_x`, as `sigNeg` of the associated
quadratic form. Constancy of the index on a connected manifold is not proved here. A Lorentzian
metric is a pseudo-Riemannian metric of index `1`.

`minkowskiMetric n` is the constant metric `diag(-1, 1, …, 1)` on `ℝ^{1+n}`, with `n` space
directions. `ofRiemannian` sends a Mathlib Riemannian metric to a pseudo-Riemannian metric of
index `0`.
-/

noncomputable section

namespace Unification.PseudoRiemannian

open Bundle ContinuousLinearMap
open scoped ContDiff Manifold

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- Promote an algebraic bilinear form on a finite-dimensional Hausdorff space to a continuous
bilinear form. Every linear map on such a space is continuous. -/
def ofBilinForm (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

@[simp]
lemma ofBilinForm_apply (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V) : ofBilinForm B v w = B v w := by
  unfold ofBilinForm
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
  exact congr_fun (LinearMap.coe_toContinuousLinearMap' (B v)) w

@[simp]
lemma ofBilinForm_toBilinForm (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : (ofBilinForm B).toBilinForm = B := by
  ext v w
  simp [toBilinForm_apply]

/-- A positive-definite quadratic form on a finite-dimensional real vector space has no negative
directions. -/
lemma sigNeg_eq_zero_of_posDef {W : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    {Q : QuadraticForm ℝ W} (hQ : Q.PosDef) : sigNeg Q = 0 := by
  obtain ⟨S, hrank, hS⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  have hbot : S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hpos : 0 < Q v := hQ v hv0
    have hmem : (⟨v, hv⟩ : S) ≠ 0 := by simpa [Submodule.mk_eq_zero] using hv0
    have hneg : 0 < -Q v := by simpa using hS ⟨v, hv⟩ hmem
    linarith
  rw [hbot, finrank_bot] at hrank
  exact hrank.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n n' : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I n M) in
/-- A pseudo-Riemannian metric of class `C^n` on `M`.

`g x` is a symmetric nondegenerate bilinear form on `T_x M`, and the section
`x ↦ g x` is `C^n` as a section of `T*M ⊗ T*M` in the sense of
`ContMDiffRiemannianMetric.contMDiff`. -/
structure PseudoRiemannianMetric where
  /-- The metric as a continuous bilinear form on each tangent space. -/
  g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  /-- Symmetry in the two tangent vectors. -/
  symm : ∀ x (v w : TangentSpace I x), g x v w = g x w v
  /-- Each `g x` is nondegenerate. -/
  nondegenerate : ∀ x, (g x).toBilinForm.Nondegenerate
  /-- The metric depends `C^n` on the base point. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g x))

namespace PseudoRiemannianMetric

/-- Lower the required differentiability of a metric. -/
def of_le (h : n' ≤ n) (g : PseudoRiemannianMetric I n M) : PseudoRiemannianMetric I n' M where
  g := g.g
  symm := g.symm
  nondegenerate := g.nondegenerate
  contMDiff := g.contMDiff.of_le h

/-- The index of `g` at `x`: the maximal dimension of a subspace of `T_x M` on which `g_x` is
negative definite. -/
def index (g : PseudoRiemannianMetric I n M) (x : M) : ℕ :=
  sigNeg (g.g x).toBilinForm.toQuadraticMap

lemma index_of_le (h : n' ≤ n) (g : PseudoRiemannianMetric I n M) (x : M) :
    (g.of_le h).index x = g.index x := rfl

@[simp] lemma apply_add_left (g : PseudoRiemannianMetric I n M) (x)
    (v₁ v₂ w : TangentSpace I x) :
    g.g x (v₁ + v₂) w = g.g x v₁ w + g.g x v₂ w := by simp

@[simp] lemma apply_add_right (g : PseudoRiemannianMetric I n M) (x)
    (v w₁ w₂ : TangentSpace I x) :
    g.g x v (w₁ + w₂) = g.g x v w₁ + g.g x v w₂ := by simp

@[simp] lemma apply_smul_left (g : PseudoRiemannianMetric I n M) (x)
    (c : ℝ) (v w : TangentSpace I x) :
    g.g x (c • v) w = c * g.g x v w := by simp

@[simp] lemma apply_smul_right (g : PseudoRiemannianMetric I n M) (x)
    (c : ℝ) (v w : TangentSpace I x) :
    g.g x v (c • w) = c * g.g x v w := by simp

@[simp] lemma apply_sub_left (g : PseudoRiemannianMetric I n M) (x)
    (v₁ v₂ w : TangentSpace I x) :
    g.g x (v₁ - v₂) w = g.g x v₁ w - g.g x v₂ w := by simp

@[simp] lemma apply_sub_right (g : PseudoRiemannianMetric I n M) (x)
    (v w₁ w₂ : TangentSpace I x) :
    g.g x v (w₁ - w₂) = g.g x v w₁ - g.g x v w₂ := by simp

@[simp] lemma apply_neg_left (g : PseudoRiemannianMetric I n M) (x)
    (v w : TangentSpace I x) : g.g x (-v) w = -g.g x v w := by simp

@[simp] lemma apply_neg_right (g : PseudoRiemannianMetric I n M) (x)
    (v w : TangentSpace I x) : g.g x v (-w) = -g.g x v w := by simp

@[simp] lemma apply_zero_left (g : PseudoRiemannianMetric I n M) (x) (w : TangentSpace I x) :
    g.g x 0 w = 0 := by simp

@[simp] lemma apply_zero_right (g : PseudoRiemannianMetric I n M) (x) (v : TangentSpace I x) :
    g.g x v 0 = 0 := by simp

lemma apply_comm (g : PseudoRiemannianMetric I n M) (x) (v w : TangentSpace I x) :
    g.g x v w = g.g x w v := g.symm x v w

end PseudoRiemannianMetric

variable (I n M) in
/-- A Lorentzian metric is a pseudo-Riemannian metric of index `1`. -/
structure LorentzianMetric extends PseudoRiemannianMetric I n M where
  index_eq_one : ∀ x, toPseudoRiemannianMetric.index x = 1

section Pairing

open scoped Manifold

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HM N]
  {b : N → M} {v w : ∀ x, TangentSpace I (b x)} {s : Set N} {x : N}

/-- The metric pairing of two `C^n` sections, over a `C^n` base map, is `C^n`. -/
lemma ContMDiffWithinAt.pseudoRiemannian_apply
    {g : PseudoRiemannianMetric I n M}
    (hv : CMDiffAt[s] n (fun m ↦ TotalSpace.mk' E (b m) (v m)) x)
    (hw : CMDiffAt[s] n (fun m ↦ TotalSpace.mk' E (b m) (w m)) x) :
    CMDiffAt[s] n (fun m ↦ g.g (b m) (v m) (w m)) x := by
  have hb : CMDiffAt[s] n b x := by
    simp only [contMDiffWithinAt_totalSpace] at hv
    exact hv.1
  have : ContMDiffWithinAt IM (I.prod 𝓘(ℝ)) n
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b m) (g.g (b m) (v m) (w m))) s x := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact ContMDiffAt.comp_contMDiffWithinAt x g.contMDiff.contMDiffAt hb
    · exact hv
    · exact hw
  simp only [contMDiffWithinAt_totalSpace] at this
  exact this.2

/-- The metric pairing of two differentiable sections, over a differentiable base map, is
differentiable. The metric is `C¹`. -/
lemma MDifferentiableWithinAt.pseudoRiemannian_apply
    {g : PseudoRiemannianMetric I 1 M}
    (hv : MDiffAt[s] (fun m ↦ TotalSpace.mk' E (b m) (v m)) x)
    (hw : MDiffAt[s] (fun m ↦ TotalSpace.mk' E (b m) (w m)) x) :
    MDiffAt[s] (fun m ↦ g.g (b m) (v m) (w m)) x := by
  have hb : MDiffAt[s] b x := by
    simp only [mdifferentiableWithinAt_totalSpace] at hv
    exact hv.1
  have : MDifferentiableWithinAt IM (I.prod 𝓘(ℝ))
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b m) (g.g (b m) (v m) (w m))) s x := by
    apply MDifferentiableWithinAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact MDifferentiableAt.comp_mdifferentiableWithinAt x
        (g.contMDiff.mdifferentiableAt one_ne_zero) hb
    · exact hv
    · exact hw
  simp only [mdifferentiableWithinAt_totalSpace] at this
  exact this.2

lemma MDifferentiableAt.pseudoRiemannian_apply
    {g : PseudoRiemannianMetric I 1 M}
    (hv : MDiffAt (fun m ↦ TotalSpace.mk' E (b m) (v m)) x)
    (hw : MDiffAt (fun m ↦ TotalSpace.mk' E (b m) (w m)) x) :
    MDiffAt (fun m ↦ g.g (b m) (v m) (w m)) x :=
  MDifferentiableWithinAt.pseudoRiemannian_apply hv hw

variable {X Y : Π x : M, TangentSpace I x} {x₀ : M}

lemma MDifferentiableAt.pseudoRiemannian_section
    {g : PseudoRiemannianMetric I 1 M}
    (hX : MDiffAt (T% X) x₀) (hY : MDiffAt (T% Y) x₀) :
    MDiffAt (fun y ↦ g.g y (X y) (Y y)) x₀ :=
  MDifferentiableAt.pseudoRiemannian_apply (b := id) hX hY

end Pairing

section OfRiemannian

open scoped Bundle RealInnerProductSpace Manifold

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem riemannianPack (n : ℕ∞ω)
    (h : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)) :
    ∃ g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) ∧
      ∀ x (v w : TangentSpace I x), ⟪v, w⟫ = g x v w :=
  h.exists_contMDiff

private def riemannianSection (n : ℕ∞ω)
    (h : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)) :
    Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  Classical.choose (riemannianPack n h)

private theorem riemannianSection_spec (n : ℕ∞ω)
    (h : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    ⟪v, w⟫ = riemannianSection n h x v w := by
  unfold riemannianSection
  exact (Classical.choose_spec (riemannianPack n h)).2 x v w

private theorem riemannianSection_smooth (n : ℕ∞ω)
    (h : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (riemannianSection n h x)) := by
  unfold riemannianSection
  exact (Classical.choose_spec (riemannianPack n h)).1

variable [h : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- A Mathlib Riemannian metric determines a pseudo-Riemannian metric, by forgetting positive
definiteness. -/
def ofRiemannian : PseudoRiemannianMetric I n M where
  g := riemannianSection n h
  symm x v w := by
    rw [← riemannianSection_spec n h x v w, ← riemannianSection_spec n h x w v]
    exact (real_inner_comm v w).symm
  nondegenerate x := by
    have hpos : ∀ v : TangentSpace I x, 0 ≤ (riemannianSection n h x).toBilinForm v v := by
      intro v
      rw [toBilinForm_apply, ← riemannianSection_spec n h x v v]
      exact real_inner_self_nonneg
    -- `nondegenerate_iff'` lives on sesquilinear forms, so it wants `LinearMap.IsSymm`
    -- rather than the bilinear-form wrapper `BilinForm.IsSymm`.
    have hsymm : LinearMap.IsSymm (riemannianSection n h x).toBilinForm := by
      rw [LinearMap.isSymm_def]
      intro v w
      simp only [toBilinForm_apply, RingHom.id_apply]
      rw [← riemannianSection_spec n h x v w, ← riemannianSection_spec n h x w v]
      exact (real_inner_comm v w).symm
    apply (LinearMap.BilinForm.nondegenerate_iff'
      (riemannianSection n h x).toBilinForm hpos hsymm).mpr
    intro v hv
    rw [toBilinForm_apply, ← riemannianSection_spec n h x v v]
    exact real_inner_self_pos.mpr hv
  contMDiff := riemannianSection_smooth n h

lemma ofRiemannian_apply (x : M) (v w : TangentSpace I x) :
    (ofRiemannian (I := I) (n := n)).g x v w = ⟪v, w⟫ :=
  (riemannianSection_spec n h x v w).symm

/-- A Riemannian metric has index `0`. -/
theorem ofRiemannian_index [FiniteDimensional ℝ E] (x : M) :
    (ofRiemannian (I := I) (n := n)).index x = 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [PseudoRiemannianMetric.index]
  apply sigNeg_eq_zero_of_posDef
  intro v hv
  rw [LinearMap.BilinMap.toQuadraticMap_apply, toBilinForm_apply, ofRiemannian_apply]
  exact real_inner_self_pos.mpr hv

end OfRiemannian

/-! ## Minkowski space -/

/-- `ℝ^{1,n}`: one time direction and `n` space directions. -/
abbrev MinkowskiSpace (n : ℕ) := Fin (n + 1) → ℝ

/-- Weights of `diag(-1, 1, …, 1)` on `Fin (n + 1)`. -/
def minkowskiWeight (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then -1 else 1

/-- The quadratic form `v ↦ -v₀² + v₁² + ⋯ + vₙ²`. -/
def minkowskiQuadratic (n : ℕ) : QuadraticForm ℝ (MinkowskiSpace n) :=
  QuadraticMap.weightedSumSquares ℝ (minkowskiWeight n)

lemma minkowskiQuadratic_radical_eq_bot (n : ℕ) : (minkowskiQuadratic n).radical = ⊥ := by
  rw [minkowskiQuadratic, QuadraticForm.radical_weightedSumSquares]
  ext v
  simp only [Submodule.mem_bot, Pi.mem_spanSubset_iff]
  constructor
  · intro hv
    ext i
    exact hv i (by
      simp only [Set.mem_ofPred_eq, minkowskiWeight]
      split_ifs <;> norm_num)
  · rintro rfl _ _
    rfl

lemma minkowskiBilin_nondegenerate (n : ℕ) :
    (QuadraticMap.associated (minkowskiQuadratic n)).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_associated_iff, QuadraticMap.nondegenerate_iff_radical_eq_bot]
  exact minkowskiQuadratic_radical_eq_bot n

lemma minkowskiQuadratic_sigNeg (n : ℕ) : sigNeg (minkowskiQuadratic n) = 1 := by
  rw [minkowskiQuadratic, QuadraticForm.sigNeg_weightedSumSquares]
  have hs : {i : Fin (n + 1) | minkowskiWeight n i < 0} = {(0 : Fin (n + 1))} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, minkowskiWeight]
    split_ifs with h <;> simp [h]
  rw [hs, Set.ncard_singleton]

lemma minkowskiForm_index (n : ℕ) :
    sigNeg (ofBilinForm (QuadraticMap.associated (minkowskiQuadratic n))).toBilinForm.toQuadraticMap
      = 1 := by
  have hQ : (ofBilinForm (QuadraticMap.associated (minkowskiQuadratic n))).toBilinForm.toQuadraticMap
      = minkowskiQuadratic n := by
    ext v
    rw [LinearMap.BilinMap.toQuadraticMap_apply, toBilinForm_apply, ofBilinForm_apply,
      QuadraticMap.associated_eq_self_apply]
  rw [hQ]
  exact minkowskiQuadratic_sigNeg n

set_option backward.isDefEq.respectTransparency false in
/-- The Minkowski metric on `ℝ^{1,n}`, constant and equal to `diag(-1, 1, …, 1)`. -/
def minkowskiMetric (n : ℕ) :
    LorentzianMetric 𝓘(ℝ, MinkowskiSpace n) ω (MinkowskiSpace n) where
  g _ := ofBilinForm (QuadraticMap.associated (minkowskiQuadratic n))
  symm _ v w := by
    simp only [ofBilinForm_apply]
    exact QuadraticMap.associated_isSymm ℝ (minkowskiQuadratic n) v w
  nondegenerate _ := by
    rw [ofBilinForm_toBilinForm]
    exact minkowskiBilin_nondegenerate n
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contMDiffAt_const
      (c := ofBilinForm (QuadraticMap.associated (minkowskiQuadratic n)))
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace,
      ofBilinForm_apply]
  index_eq_one _ := by
    simp only [PseudoRiemannianMetric.index]
    exact minkowskiForm_index n

/-- The Minkowski metric is nondegenerate. -/
theorem minkowskiMetric_nondegenerate (n : ℕ) :
    ∀ x, ((minkowskiMetric n).g x).toBilinForm.Nondegenerate :=
  (minkowskiMetric n).nondegenerate

/-- The Minkowski metric has index `1`. -/
theorem minkowskiMetric_index (n : ℕ) :
    ∀ x, (minkowskiMetric n).index x = 1 :=
  (minkowskiMetric n).index_eq_one

end Unification.PseudoRiemannian

end
