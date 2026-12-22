import DimensionalUnification.Hangs.Focusing

/-!
# Einstein's equation for the curvature of a real metric

The core takes its geometry from `S6.SpacetimeHorizonField`, where `R` is any symmetric matrix at each point and the focusing
law and the Bianchi identity are assumed. This file supplies a `SpacetimeHorizonField` in which `R` **is** the Ricci tensor of
a smooth metric, and both assumptions are theorems.

`Spacetime d` is a smooth metric on `ℝᵈ` with an orthonormal frame at each point (so the signature is `- + + ⋯`) and a smooth
symmetric stress tensor with zero divergence. For it:

* `Spacetime.bianchi`: conservation and the Bianchi identity give the one identity that the core uses.
* `Spacetime.field`: its horizons. The area change along a null direction is read from the focusing of light rays.
* `Spacetime.clausius_iff_einstein`: `δQ = T_U η δA` in every null direction at every point exactly when
  `R_ab - ½ R g_ab + Λ g_ab = 8πG T_ab` in the chart, with one `Λ` and `G = 1/(4ħη)`.

**Still assumed:** the stress tensor is conserved, the heat flux is `κ c T_ab k^a k^b`, and the temperature is `ħκ/2π`.
-/

namespace DimensionalUnification.Geometry

open Matrix DimensionalUnification.S6
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## 1. Frames invert -/

theorem atPoint_mul (p : Vec d) (A B : Tensor d) : atPoint p (A * B) = atPoint p A * atPoint p B :=
  Matrix.map_mul (f := ev p)

namespace PointFrame

variable {m : Metric d} {p : Vec d} (F : PointFrame m p)

/-- The inverse of the frame matrix, `η Eᵀ g`. -/
def coframe : Matrix (Fin d) (Fin d) ℝ := minkowskiMatrix d * F.Eᵀ * atPoint p m.g

theorem coframe_mul : F.coframe * F.E = 1 := by
  rw [coframe, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc F.Eᵀ, F.orthonormal, minkowskiMatrix_mul_self]

theorem mul_coframe : F.E * F.coframe = 1 := mul_eq_one_comm.mp F.coframe_mul

/-- A tensor is determined by its components in a frame. -/
theorem components_injective {A B : Tensor d} (h : F.components A = F.components B) : atPoint p A = atPoint p B := by
  have back : ∀ X : Tensor d, F.coframeᵀ * F.components X * F.coframe = atPoint p X := fun X => by
    have h1 : F.coframeᵀ * F.Eᵀ = 1 := by rw [← Matrix.transpose_mul, F.mul_coframe, Matrix.transpose_one]
    calc F.coframeᵀ * (F.Eᵀ * atPoint p X * F.E) * F.coframe
        = (F.coframeᵀ * F.Eᵀ) * atPoint p X * (F.E * F.coframe) := by simp only [Matrix.mul_assoc]
      _ = atPoint p X := by rw [h1, F.mul_coframe, Matrix.one_mul, Matrix.mul_one]
  rw [← back A, ← back B, h]

/-- The frame raises indices: `E η Eᵀ = g⁻¹`. -/
theorem raise : F.E * minkowskiMatrix d * F.Eᵀ = atPoint p m.inv := by
  have h1 : F.E * minkowskiMatrix d * F.Eᵀ * atPoint p m.g = 1 := by
    rw [← F.mul_coframe, coframe]
    simp only [Matrix.mul_assoc]
  have h2 : atPoint p m.g * atPoint p m.inv = 1 := by
    rw [← atPoint_mul, m.inverse]
    exact Matrix.map_one (ev p) (map_zero _) (map_one _)
  calc F.E * minkowskiMatrix d * F.Eᵀ
      = F.E * minkowskiMatrix d * F.Eᵀ * (atPoint p m.g * atPoint p m.inv) := by rw [h2, Matrix.mul_one]
    _ = atPoint p m.inv := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The trace taken in a frame is the trace taken with the inverse metric. -/
theorem trace_components (A : Tensor d) :
    minkowskiTrace (F.components A) = ev p (∑ a, ∑ b, m.inv a b * A a b) := by
  have h : minkowskiTrace (F.components A) = (atPoint p m.inv * atPoint p A).trace := by
    rw [← F.raise, minkowskiTrace, components, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, atPoint, map_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [m.invSymm b a]

theorem components_metric : F.components m.g = minkowskiMatrix d := F.orthonormal

theorem components_add (A B : Tensor d) : F.components (A + B) = F.components A + F.components B := by
  have h : atPoint p (A + B) = atPoint p A + atPoint p B := Matrix.ext fun a b => map_add (ev p) _ _
  rw [components, h, Matrix.mul_add, Matrix.add_mul]; rfl

theorem components_smul (f : Scalar d) (A : Tensor d) : F.components (f • A) = ev p f • F.components A := by
  have h : atPoint p (f • A) = ev p f • atPoint p A := Matrix.ext fun a b => map_mul (ev p) _ _
  rw [components, h, Matrix.mul_smul, Matrix.smul_mul]; rfl

end PointFrame

/-! ## 2. Divergences and constants -/

theorem divTensor_add (m : Metric d) (A B : Tensor d) (b : Fin d) :
    divTensor m (A + B) b = divTensor m A b + divTensor m B b := by
  unfold divTensor
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (∑ e, (gamma m e i a * (A + B) e b + gamma m e i b * (A + B) a e)) =
      (∑ e, (gamma m e i a * A e b + gamma m e i b * A a e)) +
        ∑ e, (gamma m e i a * B e b + gamma m e i b * B a e) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp only [Matrix.add_apply]; ring
  rw [h, Matrix.add_apply, map_add]
  ring

theorem divTensor_const_smul (m : Metric d) (r : ℝ) (A : Tensor d) (b : Fin d) :
    divTensor m ((C r : Scalar d) • A) b = C r * divTensor m A b := by
  unfold divTensor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (∑ e, (gamma m e i a * ((C r : Scalar d) • A) e b + gamma m e i b * ((C r : Scalar d) • A) a e)) =
      C r * ∑ e, (gamma m e i a * A e b + gamma m e i b * A a e) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [h, Matrix.smul_apply, smul_eq_mul, D_mul, D_const]
  ring

/-- A smooth function on the chart whose partial derivatives all vanish is constant. -/
theorem const_of_D_eq_zero (f : Scalar d) (h : ∀ b, D b f = 0) : ∃ r : ℝ, ∀ p, ev p f = r := by
  have hf : Differentiable ℝ f.val := (show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp)
  have hz : ∀ x, fderiv ℝ f.val x = 0 := fun x => by
    apply ContinuousLinearMap.coe_injective
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    exact congrArg (ev x) (h i)
  exact ⟨ev 0 f, fun p => is_const_of_fderiv_eq_zero hf hz p 0⟩

/-! ## 3. A spacetime and its horizons -/

/-- A smooth metric on `ℝᵈ` with an orthonormal frame at each point, and a smooth, symmetric, conserved stress tensor. -/
structure Spacetime (d : ℕ) where
  metric : Metric d
  frame : ∀ p, PointFrame metric p
  T : Tensor d
  T_symm : T.IsSymm
  conserved : ∀ b, divTensor metric T b = 0

/-- The constants of the horizon law, and the strength `κ` of the boost used at each point. -/
structure Scales (d : ℕ) where
  ħ : ℝ
  ħ_pos : 0 < ħ
  η : ℝ
  η_pos : 0 < η
  c : ℝ
  c_pos : 0 < c
  κ : Vec d → ℝ
  κ_pos : ∀ p, 0 < κ p

namespace Spacetime

variable (S : Spacetime d) (K : Scales d)

/-- The stress tensor in the frame at `p`. -/
def That (p : Vec d) : Matrix (Fin d) (Fin d) ℝ := (S.frame p).components S.T

/-- The Ricci tensor of the metric in the frame at `p`. -/
def Rhat (p : Vec d) : Matrix (Fin d) (Fin d) ℝ := (S.frame p).components (ricci S.metric)

theorem trace_Rhat (p : Vec d) : minkowskiTrace (S.Rhat p) = ev p (scalarCurvature S.metric) :=
  (S.frame p).trace_components _

theorem minkowskiTrace_metric (d : ℕ) : minkowskiTrace (minkowskiMatrix d) = d := by
  rw [minkowskiTrace, minkowskiMatrix_mul_self, Matrix.trace_one, Fintype.card_fin]

/-- Equality in every frame is equality of smooth tensors in the chart, for `α T = R + φ g`. -/
theorem frame_iff_chart (α : ℝ) (φ : Scalar d) :
    (∀ p, α • S.That p = S.Rhat p + ev p φ • minkowskiMatrix d) ↔
      (C α : Scalar d) • S.T = ricci S.metric + φ • S.metric.g := by
  have key : ∀ p, (α • S.That p = S.Rhat p + ev p φ • minkowskiMatrix d ↔
      (S.frame p).components ((C α : Scalar d) • S.T) =
        (S.frame p).components (ricci S.metric + φ • S.metric.g)) := fun p => by
    rw [PointFrame.components_smul, PointFrame.components_add, PointFrame.components_smul, PointFrame.components_metric]
    rfl
  constructor
  · intro h
    ext1 a b
    apply Subtype.ext
    funext p
    exact congrFun (congrFun ((S.frame p).components_injective ((key p).mp (h p))) a) b
  · intro h p
    rw [key, h]

/-- **Conservation and the Bianchi identity, in the form that the core uses.** -/
theorem bianchi (α : ℝ) (f : Vec d → ℝ) (h : ∀ p, α • S.That p = S.Rhat p + f p • minkowskiMatrix d) :
    ∃ Λ : ℝ, ∀ p, f p + (1 / 2 : ℝ) * minkowskiTrace (S.Rhat p) = Λ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨f 0 + (1 / 2 : ℝ) * minkowskiTrace (S.Rhat 0), fun p => by rw [Subsingleton.elim p 0]⟩
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  -- the factor is a smooth function, read off by taking traces
  obtain ⟨φ, hφ⟩ : ∃ φ : Scalar d, ∀ p, f p = ev p φ := by
    refine ⟨C (1 / d) * (C α * (∑ a, ∑ b, S.metric.inv a b * S.T a b) - scalarCurvature S.metric), fun p => ?_⟩
    have ht := congrArg minkowskiTrace (h p)
    have hadd : ∀ A B : Matrix (Fin d) (Fin d) ℝ, minkowskiTrace (A + B) = minkowskiTrace A + minkowskiTrace B :=
      fun A B => by simp only [minkowskiTrace, Matrix.mul_add, Matrix.trace_add]
    have hsmul : ∀ (r : ℝ) (A : Matrix (Fin d) (Fin d) ℝ), minkowskiTrace (r • A) = r * minkowskiTrace A :=
      fun r A => by simp only [minkowskiTrace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hadd, hsmul, hsmul, minkowskiTrace_metric, trace_Rhat, That, PointFrame.trace_components] at ht
    simp only [map_mul, map_sub, ev_C]
    rw [ht]
    field_simp
    ring
  have hchart := (S.frame_iff_chart α φ).mp fun p => by rw [← hφ p]; exact h p
  have hD : ∀ b, D b (φ + C (1 / 2) * scalarCurvature S.metric) = 0 := fun b => by
    have hdiv := congrArg (fun A => divTensor S.metric A b) hchart
    simp only [divTensor_const_smul, S.conserved, mul_zero, divTensor_add, contracted_bianchi_chart,
      div_scalar_metric] at hdiv
    rw [map_add, D_mul, D_const, zero_mul, zero_add, add_comm]
    exact hdiv.symm
  obtain ⟨Λ, hΛ⟩ := const_of_D_eq_zero _ hD
  refine ⟨Λ, fun p => ?_⟩
  rw [hφ, trace_Rhat, ← hΛ p, map_add, map_mul, ev_C]

/-- A bundle of light rays through `p` along the null direction `k` of the frame there. -/
def rays (p k : Vec d) (hk : IsNull k) : JetEquilibrium S.metric p ((S.frame p).E *ᵥ k) :=
  jetCongruence S.metric p _ (by rw [(S.frame p).metricForm_frame]; exact hk.1) ((S.frame p).mulVec_ne_zero hk.2)

open Classical in
/-- The change of area along the null direction `k` of the frame at `p`: `-c dθ/dλ` for those rays. -/
def deltaA (c : ℝ) (p k : Vec d) : ℝ :=
  if hk : IsNull k then -c * ev p (along (S.rays p k hk).k (expansion S.metric (S.rays p k hk).k)) else 0

/-- **Focusing.** The area change is `c R_ab k^a k^b`, with `R` the metric's own Ricci tensor. -/
theorem deltaA_eq (c : ℝ) (p k : Vec d) (hk : IsNull k) : S.deltaA c p k = c * (k ⬝ᵥ (S.Rhat p *ᵥ k)) := by
  simp only [deltaA, hk, dite_true, raychaudhuri_focusing_jet, quad_frame]
  unfold Rhat PointFrame.components
  ring

/-- The horizons of a spacetime, with nothing assumed about its curvature. -/
def field : SpacetimeHorizonField (Vec d) d where
  T := S.That
  R := S.Rhat
  bianchi := S.bianchi
  η := K.η
  η_pos := K.η_pos
  ħ := K.ħ
  ħ_pos := K.ħ_pos
  c := K.c
  c_pos := K.c_pos
  horizon p :=
    { T := S.That p
      R := S.Rhat p
      T_symm := (S.frame p).components_symm S.T_symm
      R_symm := (S.frame p).components_symm (ricci_symmetric S.metric)
      η := K.η
      η_pos := K.η_pos
      ħ := K.ħ
      ħ_pos := K.ħ_pos
      κ := K.κ p
      κ_pos := K.κ_pos p
      c := K.c
      c_pos := K.c_pos
      deltaQ := fun k => (K.κ p * K.c) * (k ⬝ᵥ (S.That p *ᵥ k))
      deltaA := S.deltaA K.c p
      TU := K.ħ * K.κ p / (2 * Real.pi)
      heat_flux := fun _ _ => rfl
      unruh_temp := rfl
      raychaudhuri_area := S.deltaA_eq K.c p }
  horizon_T _ := rfl
  horizon_R _ := rfl
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

/-- Einstein's equation in every frame is Einstein's equation in the chart. -/
theorem einstein_frame_iff_chart (α Λ : ℝ) :
    (∀ p, S.Rhat p - ((1 / 2 : ℝ) * minkowskiTrace (S.Rhat p)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
        α • S.That p) ↔
      ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b = C α * S.T a b := by
  have h1 : (∀ p, S.Rhat p - ((1 / 2 : ℝ) * minkowskiTrace (S.Rhat p)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
      α • S.That p) ↔
      ∀ p, α • S.That p = S.Rhat p + ev p (C Λ - C (1 / 2) * scalarCurvature S.metric) • minkowskiMatrix d := by
    refine forall_congr' fun p => ?_
    rw [eq_comm, trace_Rhat, map_sub, map_mul, ev_C, ev_C, sub_smul]
    constructor <;> intro h <;> rw [h] <;> abel
  rw [h1, frame_iff_chart, ← Matrix.ext_iff]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, einsteinTensor]
  constructor <;> intro h
  · rw [h]; ring
  · rw [← h]; ring

/-- **Clausius ⇔ Einstein for a real metric.** Heat balances area in every null direction at every point exactly when the
metric's own curvature obeys Einstein's equation, with one `Λ` and `G = 1/(4ħη)`. -/
theorem clausius_iff_einstein (hd : 3 ≤ d) :
    (∀ p k, IsNull k → ((S.field K).horizon p).deltaQ k =
        ((S.field K).horizon p).TU * K.η * ((S.field K).horizon p).deltaA k) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b :=
  (clausius_iff_einstein_standard hd (S.field K)).trans
    (exists_congr fun Λ => S.einstein_frame_iff_chart _ Λ)

end Spacetime

end

end DimensionalUnification.Geometry

#print axioms DimensionalUnification.Geometry.Spacetime.bianchi
#print axioms DimensionalUnification.Geometry.Spacetime.deltaA_eq
#print axioms DimensionalUnification.Geometry.Spacetime.clausius_iff_einstein
