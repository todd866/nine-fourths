import Unification.Leray.HeatCalculus

/-!
# Moving derivatives from a divergence-free field onto a kernel

Identities for step (B2) of Leray's lower bound. Throughout, `v : ℝ³ → ℝ³` is `C^∞`, compactly
supported and divergence-free, and `φ` is a `C^∞` kernel. Convolution is written
`∫ A(x − y) … dy`, and derivatives move from the field to the kernel with no change of sign
(`conv_ibp`).

**THEOREM** (`conv_fderiv_eq_div`). `∫ ∇φ(x − y) · V(y) dy = ∫ φ(x − y) (∇·V)(y) dy` for `V`
of class `C¹` with compact support.

**THEOREM** (`conv_transport`). `∫ G_τ(x − y) (v·∇)v(y) dy = ∫ (∇G_τ(x − y)·v(y)) v(y) dy`:
the transport term of `oseenOp`.

**THEOREM** (`conv_laplacian_eq_zero`). `∫ ∇φ(x − y) · Δv(y) dy = 0`.

**THEOREM** (`conv_advection`). `∫ ∇φ(x − y) · (v·∇)v(y) dy = ∫ D²φ(x − y)[v(y), v(y)] dy`.

**THEOREM** (`dir_heatKernel_pressure`). For `σ > 0` and `φ = ∂_w G_σ`,
`D²φ(z)[v, v] = ⟨pressureIntegrand σ z v, w⟩`.
-/

namespace Unification.Leray

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

noncomputable section

/-- The `j`-th coordinate `⟨eⱼ, v⟩`. -/
abbrev coord (j : Fin 3) (v : Space) : ℝ := inner ℝ (e j) v

lemma space_eq_sum (v : Space) : v = ∑ j : Fin 3, coord j v • e j := by
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' v
  simpa [EuclideanSpace.basisFun_apply] using this.symm

/-- A linear functional in coordinates: `L v = Σⱼ L eⱼ ⟨eⱼ, v⟩`. -/
lemma clm_apply_eq_sum (L : Space →L[ℝ] ℝ) (v : Space) :
    L v = ∑ j : Fin 3, L (e j) * coord j v := by
  conv_lhs => rw [space_eq_sum v]
  simp [map_sum, mul_comm]

lemma hasCompactSupport_coord {V : Space → Space} (hV : HasCompactSupport V) (j : Fin 3) :
    HasCompactSupport fun y => coord j (V y) :=
  hV.comp_left (g := coord j) (by simp)

lemma contDiff_coord {n : WithTop ℕ∞} {V : Space → Space} (hV : ContDiff ℝ n V) (j : Fin 3) :
    ContDiff ℝ n fun y => coord j (V y) :=
  (innerSL ℝ (e j)).contDiff.comp hV

lemma dir_coord {V : Space → Space} (hV : Differentiable ℝ V) (j : Fin 3) (a y : Space) :
    dir (fun y => coord j (V y)) a y = coord j (dir V a y) := by
  have h : HasFDerivAt (fun y => coord j (V y)) ((innerSL ℝ (e j)).comp (fderiv ℝ V y)) y :=
    (innerSL ℝ (e j)).hasFDerivAt.comp y (hV y).hasFDerivAt
  simp [dir, h.fderiv]

/-! ## Integrability of compactly supported products -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integrable_kernel_smul {A : Space → ℝ} (hA : Continuous A) {W : Space → E}
    (hW : Continuous W) (hWs : HasCompactSupport W) (x : Space) :
    Integrable fun y => A (x - y) • W y :=
  ((hA.comp (continuous_const.sub continuous_id)).smul hW).integrable_of_hasCompactSupport
    hWs.smul_left

lemma integrable_kernel_mul {A : Space → ℝ} (hA : Continuous A) {W : Space → ℝ}
    (hW : Continuous W) (hWs : HasCompactSupport W) (x : Space) :
    Integrable fun y => A (x - y) * W y :=
  integrable_kernel_smul hA hW hWs x

lemma continuous_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F}
    (hf : ContDiff ℝ 1 f) (v : Space) : Continuous (dir f v) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/-- `conv_ibp` for real-valued functions, written with `*`. -/
lemma conv_ibp_mul {A : Space → ℝ} (hA : ContDiff ℝ 1 A) {W : Space → ℝ} (hW : ContDiff ℝ 1 W)
    (hWs : HasCompactSupport W) (x v : Space) :
    ∫ y, A (x - y) * dir W v y = ∫ y, dir A v (x - y) * W y :=
  conv_ibp hA hW hWs x v

/-! ## The divergence identity -/

/-- The divergence `Σᵢ ⟨eᵢ, ∂ᵢV⟩`. -/
def div (V : Space → Space) (y : Space) : ℝ := ∑ i : Fin 3, coord i (dir V (e i) y)

/-- **THEOREM**. For `φ` of class `C¹` and `V` of class `C¹` with compact support,
`∫ ∇φ(x − y) · V(y) dy = ∫ φ(x − y) (∇·V)(y) dy`. -/
theorem conv_fderiv_eq_div {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) {V : Space → Space}
    (hV : ContDiff ℝ 1 V) (hVs : HasCompactSupport V) (x : Space) :
    ∫ y, fderiv ℝ φ (x - y) (V y) = ∫ y, φ (x - y) * div V y := by
  have hVd : Differentiable ℝ V := hV.differentiable (by simp)
  have hl : ∀ y, fderiv ℝ φ (x - y) (V y) =
      ∑ i : Fin 3, dir φ (e i) (x - y) * coord i (V y) := fun y => clm_apply_eq_sum _ _
  have hr : ∀ y, φ (x - y) * div V y =
      ∑ i : Fin 3, φ (x - y) * dir (fun y => coord i (V y)) (e i) y := by
    intro y; simp only [div, Finset.mul_sum, dir_coord hVd]
  simp only [hl, hr]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact (conv_ibp_mul hφ (contDiff_coord hV i) (hasCompactSupport_coord hVs i) x (e i)).symm
  · intro i _
    exact integrable_kernel_mul hφ.continuous
      (continuous_dir (contDiff_coord hV i) (e i))
      ((hasCompactSupport_coord hVs i).fderiv_apply (𝕜 := ℝ) (e i)) x
  · intro i _
    exact integrable_kernel_mul (continuous_dir hφ (e i)) (contDiff_coord hV i).continuous
      (hasCompactSupport_coord hVs i) x

/-- A linear map in coordinates: `L v = Σₖ ⟨eₖ, v⟩ L eₖ`. -/
lemma clm_apply_eq_sum' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Space →L[ℝ] F)
    (v : Space) : L v = ∑ k : Fin 3, coord k v • L (e k) := by
  conv_lhs => rw [space_eq_sum v]
  simp [map_sum]

/-- **THEOREM** (moving one derivative). For `φ` of class `C^∞` and `V` of class `C¹` with
compact support, `∫ ∇φ(x − y) · ∂ₐV(y) dy = ∫ ∇(∂ₐφ)(x − y) · V(y) dy`. -/
theorem conv_fderiv_dir {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) {V : Space → Space}
    (hV : ContDiff ℝ 1 V) (hVs : HasCompactSupport V) (x a : Space) :
    ∫ y, fderiv ℝ φ (x - y) (dir V a y) = ∫ y, fderiv ℝ (dir φ a) (x - y) (V y) := by
  have hVd : Differentiable ℝ V := hV.differentiable (by simp)
  have hl : ∀ y, fderiv ℝ φ (x - y) (dir V a y) =
      ∑ j : Fin 3, dir φ (e j) (x - y) * dir (fun y => coord j (V y)) a y := by
    intro y; rw [clm_apply_eq_sum]; simp only [dir_coord hVd]; rfl
  have hr : ∀ y, fderiv ℝ (dir φ a) (x - y) (V y) =
      ∑ j : Fin 3, dir (dir φ (e j)) a (x - y) * coord j (V y) := by
    intro y; rw [clm_apply_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show dir (dir φ a) (e j) (x - y) * _ = _
    rw [dir_comm hφ]
  have hφ1 : ∀ j, ContDiff ℝ 1 (dir φ (e j)) := fun j => contDiff_one_of_infty (contDiff_dir hφ _)
  simp only [hl, hr]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact conv_ibp_mul (hφ1 j) (contDiff_coord hV j) (hasCompactSupport_coord hVs j) x a
  · intro j _
    exact integrable_kernel_mul (continuous_dir (hφ1 j) a) (contDiff_coord hV j).continuous
      (hasCompactSupport_coord hVs j) x
  · intro j _
    exact integrable_kernel_mul (hφ1 j).continuous (continuous_dir (contDiff_coord hV j) a)
      ((hasCompactSupport_coord hVs j).fderiv_apply (𝕜 := ℝ) a) x

lemma iteratedFDeriv_two_eq_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} (hf : ContDiff ℝ ∞ f) (a y : Space) :
    iteratedFDeriv ℝ 2 f y ![a, a] = dir (dir f a) a y := by
  rw [iteratedFDeriv_two_apply, dir_dir_eq hf]
  rfl

/-- The Laplacian `Σᵢ ∂ᵢ²v`, as in `nsResidual`. -/
def lap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Space → F) (y : Space) : F :=
  ∑ i : Fin 3, iteratedFDeriv ℝ 2 v y ![e i, e i]

lemma hasCompactSupport_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} (hf : HasCompactSupport f) (a : Space) : HasCompactSupport (dir f a) :=
  hf.fderiv_apply (𝕜 := ℝ) a

lemma hasCompactSupport_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Space → F →L[ℝ] G} {W : Space → F}
    (hW : HasCompactSupport W) : HasCompactSupport fun y => L y (W y) :=
  hW.mono' fun y hy => subset_tsupport _ fun h => hy (by simp [h])

/-- **THEOREM**. For `φ` of class `C^∞` and `v` of class `C^∞`, compactly supported and
divergence-free, `∫ ∇φ(x − y) · Δv(y) dy = 0`. -/
theorem conv_laplacian_eq_zero {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) {v : Space → Space}
    (hv : ContDiff ℝ ∞ v) (hvs : HasCompactSupport v) (hdiv : ∀ y, div v y = 0) (x : Space) :
    ∫ y, fderiv ℝ φ (x - y) (lap v y) = 0 := by
  have hv1 := contDiff_one_of_infty hv
  have hdv : ∀ i, ContDiff ℝ ∞ (dir v (e i)) := fun i => contDiff_dir hv _
  have hddv : ∀ i, ContDiff ℝ ∞ (dir (dir v (e i)) (e i)) := fun i => contDiff_dir (hdv i) _
  have hint : ∀ i, Integrable fun y => fderiv ℝ φ (x - y) (dir (dir v (e i)) (e i) y) := by
    intro i
    have hc : Continuous fun y => fderiv ℝ φ (x - y) (dir (dir v (e i)) (e i) y) :=
      ((hφ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
        (hddv i).continuous
    exact hc.integrable_of_hasCompactSupport
      (hasCompactSupport_apply (hasCompactSupport_dir (hasCompactSupport_dir hvs _) _))
  have h : ∀ y, fderiv ℝ φ (x - y) (lap v y) =
      ∑ i : Fin 3, fderiv ℝ φ (x - y) (dir (dir v (e i)) (e i) y) := by
    intro y; simp only [lap, iteratedFDeriv_two_eq_dir hv, map_sum]
  simp only [h]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [conv_fderiv_dir hφ (contDiff_one_of_infty (hdv i)) (hasCompactSupport_dir hvs _),
    conv_fderiv_dir (contDiff_dir hφ _) hv1 hvs,
    conv_fderiv_eq_div (contDiff_one_of_infty (contDiff_dir (contDiff_dir hφ _) _)) hv1 hvs]
  simp [hdiv]

/-- The advection term as a sum of derivatives: `(v·∇)v = Σₖ ∂ₖ(vₖ v)` for divergence-free
`v`. -/
lemma advection_eq_sum {v : Space → Space} (hv : Differentiable ℝ v) (hdiv : ∀ y, div v y = 0)
    (y : Space) :
    fderiv ℝ v y (v y) = ∑ k : Fin 3, dir (fun y => coord k (v y) • v y) (e k) y := by
  have hk : ∀ k : Fin 3, dir (fun y => coord k (v y) • v y) (e k) y =
      coord k (dir v (e k) y) • v y + coord k (v y) • dir v (e k) y := by
    intro k
    have hc : HasFDerivAt (fun y => coord k (v y)) ((innerSL ℝ (e k)).comp (fderiv ℝ v y)) y :=
      (innerSL ℝ (e k)).hasFDerivAt.comp y (hv y).hasFDerivAt
    have h : HasFDerivAt (fun y => coord k (v y) • v y) _ y := hc.smul (hv y).hasFDerivAt
    show fderiv ℝ (fun y => coord k (v y) • v y) y (e k) = _
    rw [h.fderiv]
    simp [add_comm]
    rfl
  simp only [hk, Finset.sum_add_distrib, ← Finset.sum_smul]
  have h0 : ∑ k : Fin 3, coord k (dir v (e k) y) = 0 := hdiv y
  rw [h0, zero_smul, zero_add, clm_apply_eq_sum' (fderiv ℝ v y) (v y)]
  rfl

lemma hasCompactSupport_coord_smul {v : Space → Space} (hvs : HasCompactSupport v) (k : Fin 3) :
    HasCompactSupport fun y => coord k (v y) • v y :=
  hvs.mono' fun y hy => subset_tsupport _ fun h => hy (by simp [h])

lemma contDiff_coord_smul {n : WithTop ℕ∞} {v : Space → Space} (hv : ContDiff ℝ n v)
    (k : Fin 3) : ContDiff ℝ n fun y => coord k (v y) • v y :=
  (contDiff_coord hv k).smul hv

/-- **THEOREM** (the advection term against a kernel gradient). For `φ` of class `C^∞` and `v`
of class `C^∞`, compactly supported and divergence-free,
`∫ ∇φ(x − y) · (v·∇)v(y) dy = ∫ D²φ(x − y)[v(y), v(y)] dy`. -/
theorem conv_advection {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) {v : Space → Space}
    (hv : ContDiff ℝ ∞ v) (hvs : HasCompactSupport v) (hdiv : ∀ y, div v y = 0) (x : Space) :
    ∫ y, fderiv ℝ φ (x - y) (fderiv ℝ v y (v y)) =
      ∫ y, fderiv ℝ (fderiv ℝ φ) (x - y) (v y) (v y) := by
  have hv1 := contDiff_one_of_infty hv
  have hvd : Differentiable ℝ v := hv1.differentiable (by simp)
  have hW : ∀ k, ContDiff ℝ 1 fun y => coord k (v y) • v y := fun k => contDiff_coord_smul hv1 k
  have hcφ : Continuous fun y => fderiv ℝ φ (x - y) :=
    (hφ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
  have hl : ∀ y, fderiv ℝ φ (x - y) (fderiv ℝ v y (v y)) =
      ∑ k : Fin 3, fderiv ℝ φ (x - y) (dir (fun y => coord k (v y) • v y) (e k) y) := by
    intro y; rw [advection_eq_sum hvd hdiv y, map_sum]
  have hr : ∀ y, fderiv ℝ (fderiv ℝ φ) (x - y) (v y) (v y) =
      ∑ k : Fin 3, fderiv ℝ (dir φ (e k)) (x - y) (coord k (v y) • v y) := by
    intro y
    rw [clm_apply_eq_sum' (fderiv ℝ (fderiv ℝ φ) (x - y) (v y)) (v y)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : fderiv ℝ (dir φ (e k)) (x - y) (coord k (v y) • v y) =
        coord k (v y) • dir (dir φ (e k)) (v y) (x - y) := map_smul _ _ _
    rw [h1, dir_dir_eq hφ]
  rw [integral_congr_ae (Eventually.of_forall hl), integral_congr_ae (Eventually.of_forall hr),
    integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ =>
      conv_fderiv_dir hφ (hW k) (hasCompactSupport_coord_smul hvs k) x (e k)
  · intro k _
    have hc : Continuous fun y => fderiv ℝ (dir φ (e k)) (x - y) (coord k (v y) • v y) :=
      (((contDiff_dir hφ (e k)).continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id)).clm_apply (hW k).continuous
    exact hc.integrable_of_hasCompactSupport
      (hasCompactSupport_apply (hasCompactSupport_coord_smul hvs k))
  · intro k _
    have hc : Continuous fun y => fderiv ℝ φ (x - y) (dir (fun y => coord k (v y) • v y) (e k) y) :=
      hcφ.clm_apply (continuous_dir (hW k) (e k))
    exact hc.integrable_of_hasCompactSupport
      (hasCompactSupport_apply (hasCompactSupport_dir (hasCompactSupport_coord_smul hvs k) (e k)))

/-- **THEOREM** (the transport term). For `v` of class `C^∞`, compactly supported and
divergence-free, and `τ > 0`,
`∫ G_τ(x − y) (v·∇)v(y) dy = ∫ transportIntegrand τ (x − y) (v y) dy`, the first part of
`oseenOp τ v`. -/
theorem conv_transport {τ : ℝ} (hτ : 0 < τ) {v : Space → Space} (hv : ContDiff ℝ ∞ v)
    (hvs : HasCompactSupport v) (hdiv : ∀ y, div v y = 0) (x : Space) :
    ∫ y, heatKernel τ (x - y) • fderiv ℝ v y (v y) =
      ∫ y, transportIntegrand τ (x - y) (v y) := by
  have hv1 := contDiff_one_of_infty hv
  have hvd : Differentiable ℝ v := hv1.differentiable (by simp)
  have hG := contDiff_heatKernel τ
  have hW : ∀ k, ContDiff ℝ 1 fun y => coord k (v y) • v y := fun k => contDiff_coord_smul hv1 k
  have hl : ∀ y, heatKernel τ (x - y) • fderiv ℝ v y (v y) =
      ∑ k : Fin 3, heatKernel τ (x - y) • dir (fun y => coord k (v y) • v y) (e k) y := by
    intro y; rw [advection_eq_sum hvd hdiv y, Finset.smul_sum]
  have hr : ∀ y, transportIntegrand τ (x - y) (v y) =
      ∑ k : Fin 3, dir (heatKernel τ) (e k) (x - y) • (coord k (v y) • v y) := by
    intro y
    rw [transportIntegrand_eq hτ, clm_apply_eq_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul]; rfl
  rw [integral_congr_ae (Eventually.of_forall hl), integral_congr_ae (Eventually.of_forall hr),
    integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ =>
      conv_ibp (contDiff_one_of_infty hG) (hW k) (hasCompactSupport_coord_smul hvs k) x (e k)
  · intro k _
    exact integrable_kernel_smul (continuous_dir (contDiff_one_of_infty hG) (e k))
      (hW k).continuous (hasCompactSupport_coord_smul hvs k) x
  · intro k _
    exact integrable_kernel_smul hG.continuous (continuous_dir (hW k) (e k))
      (hasCompactSupport_dir (hasCompactSupport_coord_smul hvs k) (e k)) x

/-- **THEOREM**. For `σ > 0` and `φ = ∂_w G_σ`, `D²φ(z)[v, v] = ⟨pressureIntegrand σ z v, w⟩`. -/
theorem dir_heatKernel_pressure {σ : ℝ} (hσ : 0 < σ) (z v w : Space) :
    fderiv ℝ (fderiv ℝ (dir (heatKernel σ) w)) z v v = inner ℝ (pressureIntegrand σ z v) w := by
  have hG := contDiff_heatKernel σ
  rw [← dir_dir_eq (contDiff_dir hG w), dir_comm hG w v, dir_comm (contDiff_dir hG v) w v,
    ← pressureIntegrand_eq hσ]
  rfl

end

end Unification.Leray

#print axioms Unification.Leray.conv_fderiv_eq_div
#print axioms Unification.Leray.conv_fderiv_dir
#print axioms Unification.Leray.conv_laplacian_eq_zero
#print axioms Unification.Leray.conv_advection
#print axioms Unification.Leray.conv_transport
#print axioms Unification.Leray.dir_heatKernel_pressure
