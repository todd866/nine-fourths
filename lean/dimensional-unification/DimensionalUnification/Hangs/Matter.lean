import DimensionalUnification.Hangs.Einstein

/-!
# Matter that obeys its own wave equation

`Spacetime` takes the conservation of the stress tensor as given, and `Spacetime.einstein_iff_reversible` carries a second
condition, that light is focused. For a scalar field neither is needed.

* `div_scalarStress`: on any smooth metric, the divergence of the stress tensor of a field `φ` with potential `U` is
  `(□φ - U'(φ)) ∂φ`. So a field that obeys its wave equation has a conserved stress tensor.
* `ScalarField.einstein_iff_reversible`: for such matter every null crossing is reversible in the limit **exactly when**
  Einstein's equation holds. The second condition is gone, because the energy that crosses is a square (`energy_eq`).
* `wave_of_einstein`: the wave equation is not a further law. If Einstein's equation holds with one `Λ`, the field obeys its
  wave equation wherever it changes.
-/

namespace DimensionalUnification.Geometry

open Matrix DimensionalUnification.S6
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## 1. A scalar field on a smooth metric -/

/-- A smooth function of a smooth scalar. -/
def after (U : ℝ → ℝ) (hU : ContDiff ℝ ∞ U) (φ : Scalar d) : Scalar d :=
  ⟨fun x => U (φ.val x), hU.comp (show ContDiff ℝ ∞ φ.val from φ.property)⟩

theorem smooth_deriv {U : ℝ → ℝ} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (deriv U) := (contDiff_infty_iff_deriv.mp hU).2

theorem D_after (i : Fin d) {U : ℝ → ℝ} (hU : ContDiff ℝ ∞ U) (φ : Scalar d) :
    D i (after U hU φ) = after (deriv U) (smooth_deriv hU) φ * D i φ := by
  apply Subtype.ext
  funext x
  have hφ : DifferentiableAt ℝ φ.val x := (show ContDiff ℝ ∞ φ.val from φ.property).differentiable (by simp) x
  have h := ((hU.differentiable (by simp) (φ.val x)).hasDerivAt.comp_hasFDerivAt x hφ.hasFDerivAt).fderiv
  change fderiv ℝ (U ∘ φ.val) x (Pi.single i 1) = deriv U (φ.val x) * fderiv ℝ φ.val x (Pi.single i 1)
  rw [h]
  rfl

/-- The second covariant derivative `∇_i ∂_a φ`. -/
def hessian (m : Metric d) (φ : Scalar d) (i a : Fin d) : Scalar d := D i (D a φ) - ∑ e, gamma m e i a * D e φ

/-- The wave operator `□φ = g^{ia} ∇_i ∂_a φ`. -/
def wave (m : Metric d) (φ : Scalar d) : Scalar d := ∑ i, ∑ a, m.inv i a * hessian m φ i a

/-- `g^{ia} ∂_iφ ∂_aφ`. -/
def gradSquare (m : Metric d) (φ : Scalar d) : Scalar d := ∑ i, ∑ a, m.inv i a * (D i φ * D a φ)

/-- `∂_aφ ∂_bφ`. -/
def gradGrad (φ : Scalar d) : Tensor d := fun a b => D a φ * D b φ

/-- The stress tensor `∂_aφ ∂_bφ - (½ g^{cd} ∂_cφ ∂_dφ + V) g_ab` of a scalar field with potential energy `V`. -/
def scalarStress (m : Metric d) (φ V : Scalar d) : Tensor d := gradGrad φ + (-(C (1 / 2) * gradSquare m φ + V)) • m.g

/-! ## 2. Its divergence -/

private theorem sum_swap {M : Type*} [AddCommMonoid M] (f : Fin d → Fin d → Fin d → M) :
    ∑ i, ∑ a, ∑ e, f i a e = ∑ i, ∑ a, ∑ e, f e a i := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

private theorem sum_cycle {M : Type*} [AddCommMonoid M] (f : Fin d → Fin d → Fin d → M) :
    ∑ i, ∑ a, ∑ e, f i a e = ∑ i, ∑ a, ∑ e, f a e i := by
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem D_gradSquare (m : Metric d) (φ : Scalar d) (b : Fin d) :
    C (1 / 2) * D b (gradSquare m φ) = ∑ i, ∑ a, m.inv i a * (D a φ * hessian m φ i b) := by
  -- the three pieces of the derivative, each brought to one form
  have h1 : ∑ i, ∑ a, m.inv i a * (D i φ * D b (D a φ)) = ∑ i, ∑ a, m.inv i a * (D a φ * D i (D b φ)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by rw [m.invSymm a i, D_comm]
  have h2 : ∑ i, ∑ a, m.inv i a * (D b (D i φ) * D a φ) = ∑ i, ∑ a, m.inv i a * (D a φ * D i (D b φ)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by rw [D_comm b i]; ring
  have h3 : ∑ i, ∑ a, ∑ e, gamma m i b e * m.inv e a * (D i φ * D a φ) =
      ∑ i, ∑ a, ∑ e, m.inv i a * (D a φ * (gamma m e i b * D e φ)) := by
    rw [sum_swap]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by
      rw [gamma_symm m e b i]; ring
  have h4 : ∑ i, ∑ a, ∑ e, gamma m a b e * m.inv i e * (D i φ * D a φ) =
      ∑ i, ∑ a, ∑ e, m.inv i a * (D a φ * (gamma m e i b * D e φ)) := by
    rw [sum_cycle]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by
      rw [gamma_symm m e b i, m.invSymm a i]; ring
  have expand : D b (gradSquare m φ) =
      (∑ i, ∑ a, m.inv i a * (D b (D i φ) * D a φ)) + (∑ i, ∑ a, m.inv i a * (D i φ * D b (D a φ))) -
        (∑ i, ∑ a, ∑ e, gamma m i b e * m.inv e a * (D i φ * D a φ)) -
          ∑ i, ∑ a, ∑ e, gamma m a b e * m.inv i e * (D i φ * D a φ) := by
    simp only [gradSquare, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [D_mul, D_mul, D_inv_eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have collect : ∑ i, ∑ a, m.inv i a * (D a φ * hessian m φ i b) =
      (∑ i, ∑ a, m.inv i a * (D a φ * D i (D b φ))) -
        ∑ i, ∑ a, ∑ e, m.inv i a * (D a φ * (gamma m e i b * D e φ)) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hessian, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have half : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : Scalar d) := by
    apply Subtype.ext; funext _; change (1 / 2 : ℝ) + 1 / 2 = 1; norm_num
  rw [expand, h1, h2, h3, h4, collect]
  linear_combination ((∑ i, ∑ a, m.inv i a * (D a φ * D i (D b φ))) -
    ∑ i, ∑ a, ∑ e, m.inv i a * (D a φ * (gamma m e i b * D e φ))) * half

theorem div_gradGrad (m : Metric d) (φ : Scalar d) (b : Fin d) :
    divTensor m (gradGrad φ) b = wave m φ * D b φ + ∑ i, ∑ a, m.inv i a * (D a φ * hessian m φ i b) := by
  unfold divTensor wave
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (∑ e, (gamma m e i a * gradGrad φ e b + gamma m e i b * gradGrad φ a e)) =
      (∑ e, gamma m e i a * D e φ) * D b φ + D a φ * ∑ e, gamma m e i b * D e φ := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp only [gradGrad]; ring
  rw [h]
  simp only [gradGrad, D_mul, hessian]
  ring

/-- **What the wave equation is worth.** The divergence of the stress tensor is `(□φ - U'(φ)) ∂φ`. -/
theorem div_scalarStress (m : Metric d) (φ : Scalar d) {U : ℝ → ℝ} (hU : ContDiff ℝ ∞ U) (b : Fin d) :
    divTensor m (scalarStress m φ (after U hU φ)) b = (wave m φ - after (deriv U) (smooth_deriv hU) φ) * D b φ := by
  rw [scalarStress, divTensor_add, div_scalar_metric, div_gradGrad, map_neg, map_add, D_mul, D_const, zero_mul, zero_add,
    D_gradSquare, D_after]
  ring

/-! ## 3. Such matter in a spacetime -/

/-- A scalar field with potential `U` on a smooth metric with a frame at each point, obeying its wave equation
`□φ = U'(φ)`. -/
structure ScalarField (d : ℕ) where
  metric : Metric d
  frame : ∀ p, PointFrame metric p
  φ : Scalar d
  U : ℝ → ℝ
  smooth : ContDiff ℝ ∞ U
  obeys : wave metric φ = after (deriv U) (smooth_deriv smooth) φ

namespace ScalarField

variable (F : ScalarField d) (K : Scales d)

/-- The spacetime with this matter. Its stress tensor is conserved because the field obeys its wave equation. -/
def spacetime : Spacetime d where
  metric := F.metric
  frame := F.frame
  T := scalarStress F.metric F.φ (after F.U F.smooth F.φ)
  T_symm := Matrix.IsSymm.ext fun a b => by
    simp only [scalarStress, gradGrad, Matrix.add_apply, Matrix.smul_apply, F.metric.symm b a, mul_comm (D b F.φ)]
  conserved b := by rw [div_scalarStress, F.obeys, sub_self, zero_mul]

/-- The energy that crosses along a null direction is a square: `T_ab k^a k^b = (k^a ∂_aφ)²`. -/
theorem energy_eq (p : Vec d) {k : Vec d} (hk : IsNull k) :
    k ⬝ᵥ (F.spacetime.That p *ᵥ k) = (((F.frame p).E *ᵥ k) ⬝ᵥ fun a => ev p (D a F.φ)) ^ 2 := by
  have h1 : F.spacetime.That p = (F.frame p).components (gradGrad F.φ) +
      ev p (-(C (1 / 2) * gradSquare F.metric F.φ + after F.U F.smooth F.φ)) • minkowskiMatrix d := by
    change (F.frame p).components (scalarStress F.metric F.φ (after F.U F.smooth F.φ)) = _
    rw [scalarStress, PointFrame.components_add, PointFrame.components_smul, PointFrame.components_metric]
  have h2 : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
  have h3 : atPoint p (gradGrad F.φ) = Matrix.vecMulVec (fun a => ev p (D a F.φ)) (fun a => ev p (D a F.φ)) := by
    ext a b
    simp only [atPoint, gradGrad, map_mul, Matrix.vecMulVec_apply]
  rw [h1, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, h2, smul_zero, add_zero,
    PointFrame.components, ← quad_frame, h3, Matrix.vecMulVec_mulVec, dotProduct_smul, sq]
  rw [dotProduct_comm (fun a => ev p (D a F.φ))]
  simp

/-- **Einstein's equation says that horizons are crossed reversibly, and nothing else.** For matter that obeys its wave
equation, every null crossing at every point is a limit of finite reversible exchanges exactly when the metric's own curvature
obeys Einstein's equation, with one `Λ` and `G = 1/(4ħη)`. -/
theorem einstein_iff_reversible (hd : 3 ≤ d) :
    (∀ p k, IsNull k → F.spacetime.Reversible K p k) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor F.metric a b + C Λ * F.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * F.spacetime.T a b := by
  rw [Spacetime.einstein_iff_reversible _ K hd]
  refine ⟨And.left, fun h => ⟨h, fun p k hk => ?_⟩⟩
  have hbal := (F.spacetime.clausius_iff_einstein K hd).mpr h p k hk
  change (K.κ p * K.c) * (k ⬝ᵥ (F.spacetime.That p *ᵥ k)) =
    (K.ħ * K.κ p / (2 * Real.pi)) * K.η * F.spacetime.deltaA K.c p k at hbal
  rw [F.spacetime.deltaA_eq K.c p k hk, F.energy_eq p hk] at hbal
  have hκ := K.κ_pos p
  have hc := K.c_pos
  have hη := K.η_pos
  have hħ := K.ħ_pos
  have hT : 0 < (K.ħ * K.κ p / (2 * Real.pi)) * K.η * K.c := by positivity
  have hpos : 0 ≤ (K.ħ * K.κ p / (2 * Real.pi)) * K.η * K.c * (k ⬝ᵥ (F.spacetime.Rhat p *ᵥ k)) := by
    rw [mul_assoc _ K.c, ← hbal]
    positivity
  exact nonneg_of_mul_nonneg_right hpos hT

end ScalarField

/-! ## 4. The wave equation comes out -/

/-- **Matter's law of motion is not a further law.** If Einstein's equation holds with one `Λ` for the stress tensor of a scalar
field, the field obeys its wave equation at every point where it changes. -/
theorem wave_of_einstein (m : Metric d) (φ : Scalar d) {U : ℝ → ℝ} (hU : ContDiff ℝ ∞ U) {α Λ : ℝ} (hα : α ≠ 0)
    (h : ∀ a b, einsteinTensor m a b + C Λ * m.g a b = C α * scalarStress m φ (after U hU φ) a b)
    {p : Vec d} (hp : ∃ b, ev p (D b φ) ≠ 0) : ev p (wave m φ) = deriv U (ev p φ) := by
  obtain ⟨b, hb⟩ := hp
  have hT : (C α : Scalar d) • scalarStress m φ (after U hU φ) =
      ricci m + (C Λ - C (1 / 2) * scalarCurvature m) • m.g := by
    ext1 a c
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← h a c, einsteinTensor]
    ring
  have hdiv := congrArg (fun A => ev p (divTensor m A b)) hT
  simp only [divTensor_const_smul, div_scalarStress, divTensor_add, contracted_bianchi_chart, div_scalar_metric, map_sub,
    D_mul, D_const, zero_mul, zero_add, zero_sub, map_mul, map_add, map_neg, ev_C] at hdiv
  have hz : α * ((ev p (wave m φ) - ev p (after (deriv U) (smooth_deriv hU) φ)) * ev p (D b φ)) = 0 := by
    rw [hdiv]; ring
  have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hα)).resolve_right hb
  exact sub_eq_zero.mp h0

end

end DimensionalUnification.Geometry

#print axioms DimensionalUnification.Geometry.div_scalarStress
#print axioms DimensionalUnification.Geometry.ScalarField.einstein_iff_reversible
#print axioms DimensionalUnification.Geometry.wave_of_einstein
