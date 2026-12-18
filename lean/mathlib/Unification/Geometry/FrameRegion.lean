import Unification.Geometry.ChartFocusing
import Unification.Geometry.ConformalFRW

/-!
# A region of admissible fields from any metric with an orthonormal frame field

`Geometry/ConformalFRW.lean` builds a `FieldDiffGeom` for the one metric `e^{2x⁰} η`. Here the same
construction is made for an arbitrary `Geometry.Metric` on `ℝᵈ` given with an orthonormal frame
field: a smooth matrix field `E` (columns: coordinate components of the frame vectors) with
`Eᵀ g E = η` at every point.

**The operators.** Fields are frame components. A frame tensor `Â` has coordinate components
`A = Θᵀ Â Θ`, with the coframe `Θ = η Eᵀ g` (`ΘE = 1`); a coordinate covector `v` has frame
components `Eᵀ v`. Then
* `divF Â = Eᵀ (∇^a A_{ab})`, the Levi-Civita divergence `Geometry.divTensor` of the metric;
* `extDerivF f = Eᵀ ∂f`, the frame differential with real (Fréchet) derivatives;
* `Rhat x = E(x)ᵀ R(x) E(x)`, the metric's Ricci tensor `Geometry.ricci` in the frame.

**THEOREMS.**
* `co_mul_E`, `E_mul_co`, `E_eta_Et`: `ΘE = EΘ = 1` and `E η Eᵀ = g⁻¹`, from orthonormality.
* `lift_scalar_eta`: the coordinate tensor of `f η` is `f g`; `metric_compat`: `divF (f η) =
  extDerivF f` (from `Geometry.div_scalar_metric`).
* `lift_Rhat`: the coordinate tensor of `R̂` is `R`; `trace_Rhat`: `tr_η R̂ = g^{ab} R_{ab}`, the
  scalar curvature; `bianchi`: `divF R̂ = ½ extDerivF (tr_η R̂)`, from
  `Geometry.contracted_bianchi_chart`. Nothing about the curvature is chosen.
* `connected`: a smooth field with zero frame differential is constant on `ℝᵈ` (`E` invertible,
  then the mean value theorem).
* `geom`: the `FieldDiffGeom (Vec d) d` for any smooth conserved frame tensor `T̂`.
* `einsteinT`, `einsteinT_conserved`, `einsteinGeom`: with `T̂ = α⁻¹ (R̂ − ½ (tr R̂) η)`,
  conservation is derived from the metric's Bianchi identity; the matter is read off from the
  field equation.
* `at_ricci`: the frame Ricci tensor of the point frame `F.at x` is `R̂(x)`.

**NAMED HYPOTHESIS** (data). The frame field `E` (`FrameField`). Its existence for a given metric is not
proved here; it is constructed for every conformally flat metric in
`Geometry/ConformallyFlat.lean`.
-/

namespace Unification.Geometry.FrameRegion

open Matrix Jacobson
open Unification.Geometry.ConformalFRW (smoothScalars smoothTensors toS ev_C divTensor_add
  divTensor_mulC)
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-! ## Tensors of smooth scalars, evaluated pointwise -/

/-- The Minkowski matrix as a tensor of constant scalars. -/
def etaT (d : ℕ) : Tensor d := fun a b => C (minkowskiMatrix d a b)

theorem atPoint_etaT (x : Vec d) : atPoint x (etaT d) = minkowskiMatrix d := by
  ext a b; rfl

theorem atPoint_mul (x : Vec d) (A B : Tensor d) :
    atPoint x (A * B) = atPoint x A * atPoint x B := by
  ext a b; simp [atPoint, Matrix.mul_apply, map_sum]

theorem atPoint_transpose (x : Vec d) (A : Tensor d) : atPoint x Aᵀ = (atPoint x A)ᵀ := by
  ext a b; rfl

theorem atPoint_one (x : Vec d) : atPoint x (1 : Tensor d) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [atPoint]
  · simp [atPoint, Matrix.one_apply_ne h]

theorem tensor_ext {A B : Tensor d} (h : ∀ x, atPoint x A = atPoint x B) : A = B := by
  ext a b x
  exact congrFun (congrFun (h x) a) b

theorem etaT_mul_self : etaT d * etaT d = 1 := tensor_ext fun x => by
  rw [atPoint_mul, atPoint_etaT, atPoint_one, minkowskiMatrix_mul_self]

theorem etaT_transpose : (etaT d)ᵀ = etaT d := by
  ext a b
  simp only [etaT, Matrix.transpose_apply, minkowskiMatrix, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem g_transpose (m : Metric d) : m.gᵀ = m.g := Matrix.ext fun a b => m.symm b a

/-! ## Orthonormal frame fields -/

/-- **NAMED HYPOTHESIS** (data: an orthonormal frame field). A smooth matrix field `E` whose columns are the
coordinate components of frame vectors, with `E(x)ᵀ g(x) E(x) = η` at every point. -/
structure FrameField (m : Metric d) where
  E : Tensor d
  orthonormal : ∀ x, (atPoint x E)ᵀ * atPoint x m.g * atPoint x E = minkowskiMatrix d

variable {m : Metric d} (F : FrameField m)

/-- The frame at one point. -/
def FrameField.at (x : Vec d) : PointFrame m x := ⟨atPoint x F.E, F.orthonormal x⟩

/-- The coframe `Θ = η Eᵀ g`. -/
def FrameField.co : Tensor d := etaT d * F.Eᵀ * m.g

/-- **THEOREM**. `Θ E = 1`. -/
theorem co_mul_E : F.co * F.E = 1 := tensor_ext fun x => by
  rw [FrameField.co, atPoint_mul, atPoint_mul, atPoint_mul, atPoint_etaT, atPoint_transpose,
    atPoint_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (atPoint x F.E)ᵀ,
    F.orthonormal x, minkowskiMatrix_mul_self]

/-- **THEOREM**. `E Θ = 1`. -/
theorem E_mul_co : F.E * F.co = 1 := mul_eq_one_comm.mp (co_mul_E F)

/-- **THEOREM**. `E η Eᵀ = g⁻¹`. -/
theorem E_eta_Et : F.E * etaT d * F.Eᵀ = m.inv := by
  have h := E_mul_co F
  unfold FrameField.co at h
  calc F.E * etaT d * F.Eᵀ = F.E * etaT d * F.Eᵀ * (m.g * m.inv) := by rw [m.inverse, mul_one]
    _ = (F.E * (etaT d * F.Eᵀ * m.g)) * m.inv := by simp only [Matrix.mul_assoc]
    _ = m.inv := by rw [h, one_mul]

theorem co_transpose : F.coᵀ = m.g * F.E * etaT d := by
  rw [FrameField.co, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    g_transpose, etaT_transpose, Matrix.mul_assoc]

/-- The coordinate tensor `Θᵀ A Θ` of a tensor with frame components `A`. -/
def FrameField.lift (A : Tensor d) : Tensor d := F.coᵀ * A * F.co

/-- **THEOREM**. The coordinate tensor of `η` is `g`. -/
theorem lift_eta : F.lift (etaT d) = m.g := by
  unfold FrameField.lift
  rw [co_transpose, FrameField.co]
  calc m.g * F.E * etaT d * etaT d * (etaT d * F.Eᵀ * m.g)
      = m.g * F.E * (etaT d * etaT d) * etaT d * F.Eᵀ * m.g := by simp only [Matrix.mul_assoc]
    _ = m.g * (F.E * etaT d * F.Eᵀ) * m.g := by rw [etaT_mul_self, mul_one]; simp only [Matrix.mul_assoc]
    _ = m.g := by rw [E_eta_Et, m.inverse, one_mul]

theorem lift_smul (s : Scalar d) (A : Tensor d) : F.lift (s • A) = s • F.lift A := by
  unfold FrameField.lift; rw [Matrix.mul_smul, Matrix.smul_mul]

theorem lift_add (A B : Tensor d) : F.lift (A + B) = F.lift A + F.lift B := by
  unfold FrameField.lift; rw [Matrix.mul_add, Matrix.add_mul]

/-- **THEOREM**. The coordinate tensor of `Eᵀ A E` is `A`. -/
theorem lift_frame (A : Tensor d) : F.lift (F.Eᵀ * A * F.E) = A := by
  unfold FrameField.lift
  have h : F.coᵀ * F.Eᵀ = 1 := by
    rw [← Matrix.transpose_mul, E_mul_co, Matrix.transpose_one]
  calc F.coᵀ * (F.Eᵀ * A * F.E) * F.co = (F.coᵀ * F.Eᵀ) * A * (F.E * F.co) := by
        simp only [Matrix.mul_assoc]
    _ = A := by rw [h, E_mul_co, one_mul, mul_one]

/-! ## The admissible fields and the frame operators -/

variable [NeZero d]

/-- A smooth frame tensor field as a tensor of smooth scalars. -/
def toT (A : smoothTensors d) : Tensor d := fun a b => ⟨fun x => A.1 x a b, A.2 a b⟩

omit [NeZero d] in
theorem toT_add (A B : smoothTensors d) : toT (A + B) = toT A + toT B := by
  ext a b; rfl

omit [NeZero d] in
theorem toT_smul (c : ℝ) (A : smoothTensors d) : toT (c • A) = (C c : Scalar d) • toT A := by
  ext a b; rfl

/-- **DEFINITION**. The frame differential `(extDerivF f)_b = E^c_b ∂_c f`. -/
def extDerivF : smoothScalars d →ₗ[ℝ] (Vec d → Vec d) where
  toFun f x b := ev x (∑ c, F.E c b * D c (toS f))
  map_add' f g := by
    funext x b
    change ev x (∑ c, F.E c b * D c (toS f + toS g)) = _
    simp only [map_add, mul_add, Finset.sum_add_distrib]; rfl
  map_smul' r f := by
    funext x b
    have h : toS (r • f) = C r * toS f := rfl
    change ev x (∑ c, F.E c b * D c (toS (r • f))) = r * ev x (∑ c, F.E c b * D c (toS f))
    rw [h]
    simp only [D_mul, D_const, zero_mul, zero_add, map_sum, map_mul, ev_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring

/-- **DEFINITION**. The frame divergence: the frame components `E^c_b ∇^a A_{ac}` of the
Levi-Civita divergence of the coordinate tensor `A = Θᵀ Â Θ`. -/
def divF : smoothTensors d →ₗ[ℝ] (Vec d → Vec d) where
  toFun A x b := ev x (∑ c, F.E c b * divTensor m (F.lift (toT A)) c)
  map_add' A B := by
    funext x b
    change ev x (∑ c, F.E c b * divTensor m (F.lift (toT (A + B))) c) = _
    rw [toT_add, lift_add]
    simp only [divTensor_add, mul_add, Finset.sum_add_distrib, map_add]; rfl
  map_smul' r A := by
    funext x b
    change ev x (∑ c, F.E c b * divTensor m (F.lift (toT (r • A))) c) =
      r * ev x (∑ c, F.E c b * divTensor m (F.lift (toT A)) c)
    rw [toT_smul, lift_smul]
    have hs : (C r : Scalar d) • F.lift (toT A) = fun a e => C r * F.lift (toT A) a e := by
      funext a e; rfl
    have h : ∀ c, divTensor m ((C r : Scalar d) • F.lift (toT A)) c =
        C r * divTensor m (F.lift (toT A)) c := fun c => by
      rw [hs]; exact divTensor_mulC m r _ c
    simp only [h, map_sum, map_mul, ev_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring

theorem toT_scalarMetric (f : Vec d → ℝ) (hf : f ∈ smoothScalars d) :
    toT ⟨scalarMetricField d f, ConformalFRW.metric_mem f hf⟩ = toS ⟨f, hf⟩ • etaT d := by
  ext a b x
  simp [toT, toS, scalarMetricField, etaT, C, mul_comm]

/-- **THEOREM** (metric compatibility, from the metric). `divF (f η) = extDerivF f`. -/
theorem metric_compat (f : Vec d → ℝ) (hf : f ∈ smoothScalars d) :
    divF F ⟨scalarMetricField d f, ConformalFRW.metric_mem f hf⟩ = extDerivF F ⟨f, hf⟩ := by
  funext x b
  change ev x (∑ c, F.E c b * divTensor m (F.lift (toT _)) c) =
    ev x (∑ c, F.E c b * D c (toS ⟨f, hf⟩))
  rw [toT_scalarMetric f hf, lift_smul, lift_eta]
  simp only [div_scalar_metric]

omit [NeZero d] in
/-- **THEOREM** (connectedness, with real derivatives). A smooth field on `ℝᵈ` with zero frame
differential is constant: `Eᵀ` is invertible, so `∂f = 0`. -/
theorem connected (f : Vec d → ℝ) (hf : f ∈ smoothScalars d) (h0 : extDerivF F ⟨f, hf⟩ = 0) :
    ∃ c : ℝ, ∀ x, f x = c := by
  have hdiff : Differentiable ℝ f := (show ContDiff ℝ ∞ f from hf).differentiable (by simp)
  have hz : ∀ x, fderiv ℝ f x = 0 := fun x => by
    apply SmoothRegion.clm_eq_zero_of_single
    intro c
    let v : Vec d := fun c => ev x (D c (toS ⟨f, hf⟩))
    have hv : (atPoint x F.E)ᵀ *ᵥ v = 0 := by
      funext b
      have h := congrFun (congrFun h0 x) b
      change ev x (∑ c, F.E c b * D c (toS ⟨f, hf⟩)) = 0 at h
      simpa [Matrix.mulVec, dotProduct, atPoint, map_sum, v] using h
    have hinv : (atPoint x F.co)ᵀ * (atPoint x F.E)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← atPoint_mul, E_mul_co, atPoint_one, Matrix.transpose_one]
    have hv0 : v = 0 := by
      have := congrArg (fun w => (atPoint x F.co)ᵀ *ᵥ w) hv
      simpa [Matrix.mulVec_mulVec, hinv] using this
    exact congrFun hv0 c
  exact ⟨f 0, fun x => is_const_of_fderiv_eq_zero hdiff hz x 0⟩

/-! ## The curvature: the metric's Ricci tensor in the frame -/

/-- The Ricci tensor in the frame: `R̂(x) = E(x)ᵀ R(x) E(x)`. -/
def Rhat (x : Vec d) : Matrix (Fin d) (Fin d) ℝ := atPoint x (F.Eᵀ * ricci m * F.E)

omit [NeZero d] in
theorem Rhat_mem : Rhat F ∈ smoothTensors d := fun a b => ((F.Eᵀ * ricci m * F.E) a b).2

omit [NeZero d] in
theorem toT_Rhat : toT ⟨Rhat F, Rhat_mem F⟩ = F.Eᵀ * ricci m * F.E := by
  ext a b; rfl

omit [NeZero d] in
/-- **THEOREM**. The coordinate tensor with frame components `R̂` is the metric's Ricci tensor. -/
theorem lift_Rhat : F.lift (toT ⟨Rhat F, Rhat_mem F⟩) = ricci m := by
  rw [toT_Rhat, lift_frame]

omit [NeZero d] in
/-- **THEOREM**. The frame Ricci tensor of the point frame at `x` is `R̂(x)`. -/
theorem at_ricci (x : Vec d) : (F.at x).ricci = Rhat F x := by
  unfold PointFrame.ricci Rhat FrameField.at
  rw [atPoint_mul, atPoint_mul, atPoint_transpose]

omit [NeZero d] in
theorem ev_trace (x : Vec d) (A : Tensor d) : ev x A.trace = (atPoint x A).trace := by
  simp [Matrix.trace, Matrix.diag, atPoint, map_sum]

omit [NeZero d] in
/-- **THEOREM**. `tr_η R̂ = g^{ab} R_{ab}`: the frame trace of `R̂` is the scalar curvature. -/
theorem trace_Rhat (x : Vec d) : minkowskiTrace (Rhat F x) = ev x (scalarCurvature m) := by
  have h1 : minkowskiTrace (Rhat F x) = ev x (etaT d * (F.Eᵀ * ricci m * F.E)).trace := by
    rw [ev_trace, atPoint_mul, atPoint_etaT]; rfl
  have h2 : (etaT d * (F.Eᵀ * ricci m * F.E)).trace = (m.inv * ricci m).trace := by
    calc (etaT d * (F.Eᵀ * ricci m * F.E)).trace = ((etaT d * F.Eᵀ * ricci m) * F.E).trace := by
          simp only [Matrix.mul_assoc]
      _ = (F.E * (etaT d * F.Eᵀ * ricci m)).trace := Matrix.trace_mul_comm _ _
      _ = ((F.E * etaT d * F.Eᵀ) * ricci m).trace := by simp only [Matrix.mul_assoc]
      _ = (m.inv * ricci m).trace := by rw [E_eta_Et]
  have h3 : (m.inv * ricci m).trace = scalarCurvature m := by
    unfold scalarCurvature
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show ricci m b a = ricci m a b from congrFun (congrFun (ricci_symmetric m).eq a) b]
  rw [h1, h2, h3]

theorem traceRhat_mem : (fun x => minkowskiTrace (Rhat F x)) ∈ smoothScalars d :=
  ConformalFRW.trace_mem _ (Rhat_mem F)

theorem toS_traceRhat : toS ⟨_, traceRhat_mem F⟩ = scalarCurvature m := by
  apply Subtype.ext; funext x; exact trace_Rhat F x

/-- **THEOREM** (the contracted Bianchi identity, from the metric). `divF R̂ = ½ extDerivF (tr R̂)`,
by `Geometry.contracted_bianchi_chart` for the metric's own Ricci tensor. -/
theorem bianchi :
    divF F ⟨Rhat F, Rhat_mem F⟩ = (1 / 2 : ℝ) • extDerivF F ⟨_, traceRhat_mem F⟩ := by
  funext x b
  change ev x (∑ c, F.E c b * divTensor m (F.lift (toT _)) c) =
    (1 / 2 : ℝ) * ev x (∑ c, F.E c b * D c (toS ⟨_, traceRhat_mem F⟩))
  rw [lift_Rhat, toS_traceRhat]
  simp only [contracted_bianchi_chart, map_sum, map_mul, ev_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

omit [NeZero d] in
theorem Rhat_symm (x : Vec d) : (Rhat F x).IsSymm := by
  rw [← at_ricci]; exact PointFrame.ricci_symm _

/-! ## The region -/

/-- **CONSTRUCTION** (the frame region of a metric). `ℝᵈ` with the frame operators of the metric,
its Ricci tensor in the frame, and a smooth conserved frame tensor `T̂`. The Bianchi identity,
metric compatibility and connectedness are proved from the metric and real derivatives. -/
def geom (T : Vec d → Matrix (Fin d) (Fin d) ℝ) (hT : T ∈ smoothTensors d)
    (hdivT : divF F ⟨T, hT⟩ = 0) : FieldDiffGeom (Vec d) d where
  T := T
  R := Rhat F
  scalars := smoothScalars d
  tensors := smoothTensors d
  T_mem := hT
  R_mem := Rhat_mem F
  trace_mem := ConformalFRW.trace_mem
  metric_mem := ConformalFRW.metric_mem
  div := divF F
  extDeriv := extDerivF F
  div_T_eq_zero := hdivT
  contracted_bianchi := bianchi F
  div_scalar_metric := metric_compat F
  connected_const := connected F

/-! ## Matter read off from the field equation -/

/-- `T̂ = α⁻¹ (R̂ − ½ (tr_η R̂) η)`: the matter for which Einstein's equation holds with `Λ = 0`. -/
def einsteinT (α : ℝ) (x : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  α⁻¹ • (Rhat F x - ((1 / 2 : ℝ) * minkowskiTrace (Rhat F x)) • minkowskiMatrix d)

theorem einsteinT_mem (α : ℝ) : einsteinT F α ∈ smoothTensors d := by
  have hs : (1 / 2 : ℝ) • (fun x => minkowskiTrace (Rhat F x)) ∈ smoothScalars d :=
    (smoothScalars d).smul_mem _ (traceRhat_mem F)
  have h := (smoothTensors d).smul_mem α⁻¹ ((smoothTensors d).sub_mem (Rhat_mem F)
    (ConformalFRW.metric_mem _ hs))
  convert h using 1
  funext x
  simp [einsteinT, scalarMetricField]

omit [NeZero d] in
theorem einsteinT_eq {α : ℝ} (hα : α ≠ 0) (x : Vec d) :
    α • einsteinT F α x = Rhat F x - ((1 / 2 : ℝ) * minkowskiTrace (Rhat F x)) • minkowskiMatrix d := by
  rw [einsteinT, smul_smul, mul_inv_cancel₀ hα, one_smul]

omit [NeZero d] in
theorem einsteinT_symm (α : ℝ) (x : Vec d) : (einsteinT F α x).IsSymm := by
  unfold einsteinT
  refine Matrix.IsSymm.smul (Matrix.IsSymm.sub (Rhat_symm F x) (Matrix.IsSymm.smul ?_ _)) _
  unfold minkowskiMatrix; exact Matrix.isSymm_diagonal _

/-- **THEOREM** (conservation, derived). `divF T̂ = 0` from the field equation, the metric's
Bianchi identity and metric compatibility. -/
theorem einsteinT_conserved {α : ℝ} (hα : α ≠ 0) : divF F ⟨einsteinT F α, einsteinT_mem F α⟩ = 0 :=
  field_conservation_of_einstein (smoothScalars d) (smoothTensors d) ConformalFRW.trace_mem
    ConformalFRW.metric_mem (divF F) (extDerivF F) (metric_compat F) (Rhat F) (Rhat_mem F)
    (bianchi F) (einsteinT F α) (einsteinT_mem F α) hα (einsteinT_eq F hα)

/-- **CONSTRUCTION**. The frame region of the metric with the matter `einsteinT`. -/
def einsteinGeom {α : ℝ} (hα : α ≠ 0) : FieldDiffGeom (Vec d) d :=
  geom F (einsteinT F α) (einsteinT_mem F α) (einsteinT_conserved F hα)

omit [NeZero d] in
/-- **THEOREM**. On the null cone, `k·R̂ k = α k·T̂ k` for the matter `einsteinT`. -/
theorem quad_einsteinT {α : ℝ} (hα : α ≠ 0) (x : Vec d) {k : Vec d} (hk : IsNull k) :
    k ⬝ᵥ (Rhat F x *ᵥ k) = α * (k ⬝ᵥ (einsteinT F α x *ᵥ k)) := by
  have h := einsteinT_eq F hα x
  have h0 : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
  rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, h, Matrix.sub_mulVec,
    dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, h0, smul_zero, sub_zero]

end

end Unification.Geometry.FrameRegion

#print axioms Unification.Geometry.FrameRegion.etaT
#print axioms Unification.Geometry.FrameRegion.atPoint_etaT
#print axioms Unification.Geometry.FrameRegion.atPoint_mul
#print axioms Unification.Geometry.FrameRegion.atPoint_transpose
#print axioms Unification.Geometry.FrameRegion.atPoint_one
#print axioms Unification.Geometry.FrameRegion.tensor_ext
#print axioms Unification.Geometry.FrameRegion.etaT_mul_self
#print axioms Unification.Geometry.FrameRegion.etaT_transpose
#print axioms Unification.Geometry.FrameRegion.g_transpose
#print axioms Unification.Geometry.FrameRegion.FrameField
#print axioms Unification.Geometry.FrameRegion.FrameField.at
#print axioms Unification.Geometry.FrameRegion.FrameField.co
#print axioms Unification.Geometry.FrameRegion.co_mul_E
#print axioms Unification.Geometry.FrameRegion.E_mul_co
#print axioms Unification.Geometry.FrameRegion.E_eta_Et
#print axioms Unification.Geometry.FrameRegion.co_transpose
#print axioms Unification.Geometry.FrameRegion.FrameField.lift
#print axioms Unification.Geometry.FrameRegion.lift_eta
#print axioms Unification.Geometry.FrameRegion.lift_smul
#print axioms Unification.Geometry.FrameRegion.lift_add
#print axioms Unification.Geometry.FrameRegion.lift_frame
#print axioms Unification.Geometry.FrameRegion.toT
#print axioms Unification.Geometry.FrameRegion.toT_add
#print axioms Unification.Geometry.FrameRegion.toT_smul
#print axioms Unification.Geometry.FrameRegion.extDerivF
#print axioms Unification.Geometry.FrameRegion.divF
#print axioms Unification.Geometry.FrameRegion.toT_scalarMetric
#print axioms Unification.Geometry.FrameRegion.metric_compat
#print axioms Unification.Geometry.FrameRegion.connected
#print axioms Unification.Geometry.FrameRegion.Rhat
#print axioms Unification.Geometry.FrameRegion.Rhat_mem
#print axioms Unification.Geometry.FrameRegion.toT_Rhat
#print axioms Unification.Geometry.FrameRegion.lift_Rhat
#print axioms Unification.Geometry.FrameRegion.at_ricci
#print axioms Unification.Geometry.FrameRegion.ev_trace
#print axioms Unification.Geometry.FrameRegion.trace_Rhat
#print axioms Unification.Geometry.FrameRegion.traceRhat_mem
#print axioms Unification.Geometry.FrameRegion.toS_traceRhat
#print axioms Unification.Geometry.FrameRegion.bianchi
#print axioms Unification.Geometry.FrameRegion.Rhat_symm
#print axioms Unification.Geometry.FrameRegion.geom
#print axioms Unification.Geometry.FrameRegion.einsteinT
#print axioms Unification.Geometry.FrameRegion.einsteinT_mem
#print axioms Unification.Geometry.FrameRegion.einsteinT_eq
#print axioms Unification.Geometry.FrameRegion.einsteinT_symm
#print axioms Unification.Geometry.FrameRegion.einsteinT_conserved
#print axioms Unification.Geometry.FrameRegion.einsteinGeom
#print axioms Unification.Geometry.FrameRegion.quad_einsteinT
