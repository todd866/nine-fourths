import Unification.Geometry.FieldRegion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A continuum region: smooth fields on an open connected set, with Fréchet derivatives

The instance of `FieldDiffGeom` on an open, preconnected set `U ⊆ ℝᵈ`, in the frame's own
coordinates (metric `G = diag(−1, 1, …, 1)`).

* `ext U f`: a field on `U`, extended by `0` off `U`. `scalars U`: the fields whose extension is
  `C^∞` on `U` (`ContDiffOn ℝ ∞`). `tensors U`: matrix fields whose entries are in `scalars U`.
* `partialL hU b`: the real partial derivative `∂_b f (x) = fderiv ℝ (ext U f) x (e_b)`, a linear
  map on `scalars U`. At `x ∈ U` it depends only on `f` near `x`, because `U` is open.
* `extDeriv hU f = (∂_b f)_b` and `div hU A = (Σ_a G^{aa} ∂_a A_{ab})_b`.

**THEOREMS.**
* `metric_compat`: `div (f G) = extDeriv f` for every smooth `f`.
* `connected`: on an open preconnected `U`, a smooth `f` with `extDeriv f = 0` is constant. This is
  the integration step of Jacobson's argument with real derivatives; the proof is Mathlib's
  `IsOpen.exists_is_const_of_fderiv_eq_zero` (mean value theorem plus connectedness).
* `fieldGeom`: any smooth conserved `T` and smooth `R` satisfying the contracted Bianchi identity
  give a `FieldDiffGeom ↥U d`.
-/

namespace Unification.Jacobson.SmoothRegion

open Matrix
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ} (U : Set (Fin d → ℝ))

/-- The frame's signature `G^{aa} = G_{aa}`: `−1` for `a = 0`, `1` otherwise. -/
def eta (a : Fin d) : ℝ := if a.val = 0 then -1 else 1

theorem eta_mul_self (a : Fin d) : eta a * eta a = 1 := by
  unfold eta; split <;> norm_num

theorem minkowskiMatrix_apply (a b : Fin d) :
    minkowskiMatrix d a b = if a = b then eta a else 0 := by
  unfold minkowskiMatrix eta
  rw [Matrix.diagonal_apply]

theorem minkowskiTrace_eq_sum (A : Matrix (Fin d) (Fin d) ℝ) :
    minkowskiTrace A = ∑ a, eta a * A a a := by
  unfold minkowskiTrace minkowskiMatrix eta
  simp [Matrix.trace, Matrix.diagonal_mul]

open Classical in
/-- A field on `U` extended by `0` off `U`. -/
def ext (f : U → ℝ) : (Fin d → ℝ) → ℝ := fun y => if h : y ∈ U then f ⟨y, h⟩ else 0

theorem ext_apply (f : U → ℝ) (x : U) : ext U f x = f x := by
  simp [ext, x.2]

theorem ext_add (f g : U → ℝ) : ext U (f + g) = ext U f + ext U g := by
  funext y; simp only [ext, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]; split_ifs <;> simp

theorem ext_smul (c : ℝ) (f : U → ℝ) : ext U (c • f) = c • ext U f := by
  funext y; simp only [ext, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]; split_ifs <;> simp

theorem ext_zero : ext U (0 : U → ℝ) = 0 := by
  funext y; simp only [ext, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]; split_ifs <;> simp

/-- Smooth scalar fields on `U`: the extension is `C^∞` on `U`. -/
def scalars : Submodule ℝ (U → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ (ext U f) U}
  zero_mem' := by
    change ContDiffOn ℝ ∞ (ext U 0) U
    rw [ext_zero]; exact contDiffOn_const
  add_mem' := fun {f g} hf hg => by
    change ContDiffOn ℝ ∞ (ext U (f + g)) U
    rw [ext_add]; exact ContDiffOn.add hf hg
  smul_mem' := fun c f hf => by
    change ContDiffOn ℝ ∞ (ext U (c • f)) U
    rw [ext_smul]; exact ContDiffOn.const_smul c hf

/-- Smooth tensor fields on `U`: every entry is a smooth scalar field. -/
def tensors : Submodule ℝ (U → Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | ∀ a b, (fun x => A x a b) ∈ scalars U}
  zero_mem' := fun _ _ => (scalars U).zero_mem
  add_mem' := fun {A B} hA hB a b => (scalars U).add_mem (hA a b) (hB a b)
  smul_mem' := fun c A hA a b => (scalars U).smul_mem c (hA a b)

theorem trace_mem (A : U → Matrix (Fin d) (Fin d) ℝ) (hA : A ∈ tensors U) :
    (fun x => minkowskiTrace (A x)) ∈ scalars U := by
  have : (fun x => minkowskiTrace (A x)) = ∑ a, eta a • (fun x => A x a a) := by
    funext x
    rw [minkowskiTrace_eq_sum, Finset.sum_apply]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun a _ => (scalars U).smul_mem _ (hA a a)

theorem metric_mem (f : U → ℝ) (hf : f ∈ scalars U) : scalarMetricField d f ∈ tensors U := by
  intro a b
  have : (fun x => scalarMetricField d f x a b) = minkowskiMatrix d a b • f := by
    funext x
    simp [scalarMetricField, mul_comm]
  rw [this]
  exact (scalars U).smul_mem _ hf

variable {U}

theorem differentiableAt (hU : IsOpen U) {f : U → ℝ} (hf : f ∈ scalars U) (x : U) :
    DifferentiableAt ℝ (ext U f) x :=
  ((show ContDiffOn ℝ ∞ (ext U f) U from hf).differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds x.2)

/-- **DEFINITION**. The real partial derivative along `x^b`, `∂_b f (x) = Df(x) e_b`, as a linear
map on smooth fields. -/
def partialL (hU : IsOpen U) (b : Fin d) : scalars U →ₗ[ℝ] (U → ℝ) where
  toFun f x := fderiv ℝ (ext U f.1) x (Pi.single b 1)
  map_add' f g := by
    funext x
    change fderiv ℝ (ext U (f.1 + g.1)) x _ = _ + _
    rw [ext_add, fderiv_add (differentiableAt hU f.2 x) (differentiableAt hU g.2 x)]
    rfl
  map_smul' c f := by
    funext x
    change fderiv ℝ (ext U (c • f.1)) x _ = c * _
    rw [ext_smul, fderiv_const_smul (differentiableAt hU f.2 x)]
    rfl

/-- **DEFINITION**. The differential `extDeriv f = (∂_b f)_b` on smooth fields. -/
def extDeriv (hU : IsOpen U) : scalars U →ₗ[ℝ] (U → Fin d → ℝ) where
  toFun f x b := partialL hU b f x
  map_add' f g := by funext x b; simp [map_add]
  map_smul' c f := by funext x b; simp [map_smul]

/-- An entry of a smooth tensor field, as a smooth scalar field. -/
def entry (A : tensors U) (a b : Fin d) : scalars U := ⟨fun x => A.1 x a b, A.2 a b⟩

/-- **DEFINITION**. The divergence `(div A)_b = Σ_a G^{aa} ∂_a A_{ab}` on smooth tensor fields. -/
def div (hU : IsOpen U) : tensors U →ₗ[ℝ] (U → Fin d → ℝ) where
  toFun A x b := ∑ a, eta a * partialL hU a (entry A a b) x
  map_add' A B := by
    funext x b
    have h : ∀ a, entry (A + B) a b = entry A a b + entry B a b := fun a => rfl
    simp only [h, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    funext x b
    have h : ∀ a, entry (c • A) a b = c • entry A a b := fun a => rfl
    simp only [h, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

/-- **THEOREM** (metric compatibility). `div (f G) = extDeriv f` for every smooth `f`. -/
theorem metric_compat (hU : IsOpen U) (f : U → ℝ) (hf : f ∈ scalars U) :
    div hU ⟨scalarMetricField d f, metric_mem U f hf⟩ = extDeriv hU ⟨f, hf⟩ := by
  funext x b
  have h : ∀ a, entry ⟨scalarMetricField d f, metric_mem U f hf⟩ a b =
      minkowskiMatrix d a b • (⟨f, hf⟩ : scalars U) := fun a => by
    apply Subtype.ext; funext y
    simp [entry, scalarMetricField, mul_comm]
  change ∑ a, eta a * partialL hU a (entry _ a b) x = partialL hU b ⟨f, hf⟩ x
  simp only [h, map_smul, Pi.smul_apply, smul_eq_mul, minkowskiMatrix_apply, ite_mul,
    zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ b]
  simp only [Finset.mem_univ, ite_true, ← mul_assoc, eta_mul_self, one_mul]

theorem clm_eq_zero_of_single {L : (Fin d → ℝ) →L[ℝ] ℝ} (h : ∀ b, L (Pi.single b 1) = 0) :
    L = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : Pi.single i (v i) = v i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    funext j; simp [Pi.single_apply]
  rw [hi, map_smul, h i, smul_zero]

/-- **THEOREM** (Jacobson's integration step with real derivatives). On an open preconnected
`U`, a smooth field whose differential vanishes is constant. -/
theorem connected (hU : IsOpen U) (hc : IsPreconnected U) (f : U → ℝ) (hf : f ∈ scalars U)
    (h0 : extDeriv hU ⟨f, hf⟩ = 0) : ∃ c : ℝ, ∀ x, f x = c := by
  have hdiff : DifferentiableOn ℝ (ext U f) U :=
    (show ContDiffOn ℝ ∞ (ext U f) U from hf).differentiableOn (by simp)
  have hzero : U.EqOn (fderiv ℝ (ext U f)) 0 := by
    intro y hy
    apply clm_eq_zero_of_single
    intro b
    exact congrFun (congrFun h0 ⟨y, hy⟩) b
  obtain ⟨c, hc'⟩ := hU.exists_is_const_of_fderiv_eq_zero hc hdiff hzero
  exact ⟨c, fun x => by rw [← ext_apply U f x]; exact hc' x x.2⟩

/-- **THEOREM**. The restriction of a globally smooth function is a smooth field on `U`. -/
theorem mem_scalars_of_contDiff {f : U → ℝ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
    (h : ∀ x : U, f x = F x) : f ∈ scalars U := by
  change ContDiffOn ℝ ∞ (ext U f) U
  refine hF.contDiffOn.congr fun y hy => ?_
  simp [ext, hy, h ⟨y, hy⟩]

/-- **THEOREM**. On an open `U`, the partial derivative of the restriction of a globally smooth `F`
is the partial derivative of `F`. -/
theorem partialL_of_contDiff (hU : IsOpen U) {f : U → ℝ} (hf : f ∈ scalars U)
    (F : (Fin d → ℝ) → ℝ) (h : ∀ x : U, f x = F x) (b : Fin d) (x : U) :
    partialL hU b ⟨f, hf⟩ x = fderiv ℝ F x (Pi.single b 1) := by
  change fderiv ℝ (ext U f) x _ = _
  have hev : ext U f =ᶠ[𝓝 (x : Fin d → ℝ)] F :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds x.2) fun y hy => by simp [ext, hy, h ⟨y, hy⟩]
  rw [hev.fderiv_eq]

/-- **CONSTRUCTION** (a continuum region). On an open preconnected `U`, smooth `T` and `R` with
`div T = 0` and `div R = ½ extDeriv (tr_G R)` give a `FieldDiffGeom`; metric compatibility and
connectedness are proved (`metric_compat`, `connected`). -/
def fieldGeom (hU : IsOpen U) (hc : IsPreconnected U) (T R : U → Matrix (Fin d) (Fin d) ℝ)
    (hT : T ∈ tensors U) (hR : R ∈ tensors U) (hdivT : div hU ⟨T, hT⟩ = 0)
    (hbianchi : div hU ⟨R, hR⟩ = (1 / 2 : ℝ) • extDeriv hU ⟨_, trace_mem U R hR⟩) :
    FieldDiffGeom U d where
  T := T
  R := R
  scalars := scalars U
  tensors := tensors U
  T_mem := hT
  R_mem := hR
  trace_mem := trace_mem U
  metric_mem := metric_mem U
  div := div hU
  extDeriv := extDeriv hU
  div_T_eq_zero := hdivT
  contracted_bianchi := hbianchi
  div_scalar_metric := metric_compat hU
  connected_const := connected hU hc

end

end Unification.Jacobson.SmoothRegion

#print axioms Unification.Jacobson.SmoothRegion.eta_mul_self
#print axioms Unification.Jacobson.SmoothRegion.minkowskiMatrix_apply
#print axioms Unification.Jacobson.SmoothRegion.minkowskiTrace_eq_sum
#print axioms Unification.Jacobson.SmoothRegion.ext_apply
#print axioms Unification.Jacobson.SmoothRegion.ext_add
#print axioms Unification.Jacobson.SmoothRegion.ext_smul
#print axioms Unification.Jacobson.SmoothRegion.ext_zero
#print axioms Unification.Jacobson.SmoothRegion.trace_mem
#print axioms Unification.Jacobson.SmoothRegion.metric_mem
#print axioms Unification.Jacobson.SmoothRegion.differentiableAt
#print axioms Unification.Jacobson.SmoothRegion.metric_compat
#print axioms Unification.Jacobson.SmoothRegion.clm_eq_zero_of_single
#print axioms Unification.Jacobson.SmoothRegion.connected
#print axioms Unification.Jacobson.SmoothRegion.mem_scalars_of_contDiff
#print axioms Unification.Jacobson.SmoothRegion.partialL_of_contDiff
