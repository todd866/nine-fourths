import Unification.PseudoRiemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Tactic.LinearCombination

/-!
# Levi-Civita connection of a pseudo-Riemannian metric

A connection on `TM` is Levi-Civita for a pseudo-Riemannian metric `g` when it is torsion-free and
compatible with `g`. The Koszul formula determines `g(∇_X Y, Z)` for differentiable fields. Mathlib
recovers `∇_X Y` from that scalar by the Riesz map of a positive-definite inner product. The same
algebra works for a symmetric nondegenerate form: `LinearMap.BilinForm.toDual` supplies the musical
isomorphism, and nondegeneracy replaces `inner_self_eq_zero` in the uniqueness argument.

On a Riemannian metric, `ofRiemannian` and Mathlib's `CovariantDerivative.leviCivitaConnection`
agree on differentiable vector fields.
-/

noncomputable section

namespace Unification.PseudoRiemannian

open Bundle FiberBundle Function VectorField
open scoped Manifold ContDiff

section funpropsetup

attribute [fun_prop] MDifferentiable MDifferentiableAt
  MDifferentiable.add MDifferentiableAt.add
  mdifferentiableAt_fun_add_section MDifferentiableAt.fun_smul_section
  MDifferentiableAt.pseudoRiemannian_section

end funpropsetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

variable (g : PseudoRiemannianMetric I 1 M)

variable {X Y Z : Π x : M, TangentSpace I x}

variable (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))

local syntax:max "∇" term:arg term:arg : term
local macro_rules | `(∇ $X $σ) => `(fun (x : M) ↦ cov $σ x ($X x))

local notation "⟪" X ", " Y "⟫" => fun x ↦ g.g x (X x) (Y x)

/-- Raise the first index of a continuous bilinear form with `B.toDual`.
`B (raiseIndex B Φ hB v) w = Φ v w`.

The fibre is a Hausdorff finite-dimensional topological vector space, not a normed space:
`TangentSpace` deliberately does not carry the model norm. -/
def raiseIndex {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (B Φ : V →L[ℝ] V →L[ℝ] ℝ) (hB : B.toBilinForm.Nondegenerate) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    ((B.toBilinForm.toDual hB).symm.toLinearMap ∘ₗ
      (LinearMap.toContinuousLinearMap.symm.toLinearMap ∘ₗ Φ.toLinearMap))

lemma raiseIndex_apply {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (B Φ : V →L[ℝ] V →L[ℝ] ℝ) (hB : B.toBilinForm.Nondegenerate) (v w : V) :
    B (raiseIndex B Φ hB v) w = Φ v w := by
  rw [← ContinuousLinearMap.toBilinForm_apply]
  simp only [raiseIndex, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.coe_toContinuousLinearMap_symm]
  exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) _ _

omit [FiniteDimensional ℝ E] in
/-- A tangent vector is determined by its metric pairings with differentiable vector fields. -/
lemma injective_g_mdifferentiableAt_vectorField (x : M) :
    Function.Injective
      (fun X₀ : TangentSpace I x ↦
        fun (Z : Π x : M, TangentSpace I x) (_ : MDiffAt (T% Z) x) ↦ g.g x X₀ (Z x)) := by
  intro X₀ Y₀ h
  refine sub_eq_zero.mp ?_
  refine (g.nondegenerate x).1 (X₀ - Y₀) fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, PseudoRiemannianMetric.apply_sub_left]
  have hz := congr($h (FiberBundle.extend E z) (mdifferentiableAt_extend I E z))
  simp only [FiberBundle.extend_apply_self] at hz
  rw [hz, sub_self]

/-- A covariant derivative on `TM` is a Levi-Civita connection for `g` when it is torsion-free and
`g`-compatible: `X(g(Y, Z)) = g(∇_X Y, Z) + g(Y, ∇_X Z)`. -/
structure IsLeviCivita : Prop where
  metricCompatible :
    ∀ {x : M} (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x},
      MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        d% (fun y ↦ g.g y (Y y) (Z y)) x (X x) =
          g.g x (cov Y x (X x)) (Z x) + g.g x (Y x) (cov Z x (X x))
  torsionFree : cov.torsion = 0

namespace IsLeviCivita

variable {I g cov cov'} {x : M}

/-- The Koszul formula: `g(∇_X Y, Z)` for differentiable `X`, `Y` and `Z`, written without `∇`. -/
lemma apply_eq (h : IsLeviCivita I g cov)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    ⟪∇ X Y, Z⟫ x =
      (d% ⟪Y, Z⟫ x (X x) + d% ⟪Z, X⟫ x (Y x) - d% ⟪X, Y⟫ x (Z x)
        - ⟪Y, VectorField.mlieBracket I X Z⟫ x
        - ⟪Z, VectorField.mlieBracket I Y X⟫ x
        + ⟪X, VectorField.mlieBracket I Z Y⟫ x) / 2 := by
  have eq1a := h.metricCompatible X hY hZ
  have eq2a := h.metricCompatible Y hZ hX
  have eq3a := h.metricCompatible Z hX hY
  have eq1b := congr(g.g x (Y x) ($(h.torsionFree) x (X x) (Z x)))
  have eq2b := congr(g.g x (Z x) ($(h.torsionFree) x (Y x) (X x)))
  have eq3b := congr(g.g x (X x) ($(h.torsionFree) x (Z x) (Y x)))
  simp (disch := fun_prop) [PseudoRiemannianMetric.apply_comm,
    PseudoRiemannianMetric.apply_sub_right, CovariantDerivative.torsion_apply] at *
  linear_combination -(eq1a + eq1b + eq2a + eq2b - eq3a - eq3b) / 2

/-- Koszul formula with the direction `X` an arbitrary tangent vector, extended to a differentiable
field. -/
lemma apply_eq_extend (h : IsLeviCivita I g cov)
    (X₀ : TangentSpace I x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    g.g x (cov Y x X₀) (Z x) =
      (d% ⟪Y, Z⟫ x X₀ + d% ⟪Z, FiberBundle.extend E X₀⟫ x (Y x)
        - d% ⟪FiberBundle.extend E X₀, Y⟫ x (Z x)
        - ⟪Y, VectorField.mlieBracket I (FiberBundle.extend E X₀) Z⟫ x
        - ⟪Z, VectorField.mlieBracket I Y (FiberBundle.extend E X₀)⟫ x
        + g.g x X₀ (VectorField.mlieBracket I Z Y x)) / 2 := by
  nth_rw 1 [← FiberBundle.extend_apply_self E X₀]
  simp_rw [h.apply_eq (mdifferentiableAt_extend I E X₀) hY hZ]
  simp

/-- Two Levi-Civita connections for `g` agree on differentiable vector fields. -/
theorem uniqueness (hcov : IsLeviCivita I g cov) (hcov' : IsLeviCivita I g cov')
    (hY : MDiffAt (T% Y) x) (X₀ : TangentSpace I x) :
    cov Y x X₀ = cov' Y x X₀ := by
  apply injective_g_mdifferentiableAt_vectorField I g x
  ext Z hZ
  exact (hcov.apply_eq_extend X₀ hY hZ).trans (hcov'.apply_eq_extend X₀ hY hZ).symm

end IsLeviCivita

section existence

variable {x : M}

variable (X Y Z) in
/-- The scalar `g(∇_X Y, Z)` from the Koszul formula, before the musical isomorphism. -/
def leviCivitaAuxInner (x : M) : ℝ :=
  (d% ⟪Y, Z⟫ x (X x) + d% ⟪Z, X⟫ x (Y x) - d% ⟪X, Y⟫ x (Z x)
    - ⟪Y, VectorField.mlieBracket I X Z⟫ x
    - ⟪Z, VectorField.mlieBracket I Y X⟫ x
    + ⟪X, VectorField.mlieBracket I Z Y⟫ x) / 2

theorem tensorialAt_leviCivitaAuxInner₁ (x : M)
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    TensorialAt I E (leviCivitaAuxInner I g · Y Z x) x where
  smul hf hX := by
    simp (disch := fun_prop) [leviCivitaAuxInner, mvfderiv_fun_mul,
      mlieBracket_smul_left, mlieBracket_smul_right,
      PseudoRiemannianMetric.apply_add_right, PseudoRiemannianMetric.apply_comm]
    ring
  add hX₁ hX₂ := by
    simp (disch := fun_prop) [leviCivitaAuxInner, mlieBracket_add_right, mlieBracket_add_left,
      mvfderiv_fun_add, PseudoRiemannianMetric.apply_add_right]
    ring

theorem tensorialAt_leviCivitaAuxInner₃ (x : M)
    (hY : MDiffAt (T% Y) x) (hX : MDiffAt (T% X) x) :
    TensorialAt I E (leviCivitaAuxInner I g X Y · x) x where
  smul hf hZ := by
    simp (disch := fun_prop) [leviCivitaAuxInner,
      mlieBracket_smul_right, mlieBracket_smul_left, mvfderiv_fun_mul,
      PseudoRiemannianMetric.apply_add_right, PseudoRiemannianMetric.apply_comm]
    ring
  add hZ₁ hZ₂ := by
    simp (disch := fun_prop) [leviCivitaAuxInner,
      mlieBracket_add_right, mlieBracket_add_left, mvfderiv_fun_add,
      PseudoRiemannianMetric.apply_add_right]
    ring

/-- `∇ Y` at `x`, as a continuous endomorphism, when `Y` is differentiable at `x`. -/
def leviCivitaAuxOfMDiffAt {x : M} (hY : MDiffAt (T% Y) x) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  raiseIndex (g.g x)
    (TensorialAt.mkHom₂ (fun X Z ↦ leviCivitaAuxInner I g X Y Z x) x
      (fun _Z hZ ↦ tensorialAt_leviCivitaAuxInner₁ I g x hY hZ)
      (fun _X hX ↦ tensorialAt_leviCivitaAuxInner₃ I g x hY hX))
    (g.nondegenerate x)

theorem leviCivitaAuxOfMDiffAt_apply
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    g.g x (leviCivitaAuxOfMDiffAt I g hY (X x)) (Z x) = leviCivitaAuxInner I g X Y Z x := by
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [leviCivitaAuxOfMDiffAt, raiseIndex_apply, TensorialAt.mkHom₂_apply _ _ hX hZ]

open scoped Classical in
/-- The same endomorphism, with value `0` when `Y` is not differentiable at `x`. -/
def leviCivitaAux (Y : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  if hY : MDiffAt (T% Y) x then leviCivitaAuxOfMDiffAt I g hY else 0

theorem leviCivitaAux_apply
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    g.g x (leviCivitaAux I g Y x (X x)) (Z x) = leviCivitaAuxInner I g X Y Z x := by
  simp [leviCivitaAux, hY, leviCivitaAuxOfMDiffAt_apply I g hX hY hZ]

lemma isCovariantDerivativeOn_leviCivitaAux :
    IsCovariantDerivativeOn E (leviCivitaAux I g (M := M)) where
  add {Y Y'} x hY hY' _ := by
    apply injective_eval_mdifferentiableAt_vectorField I (TangentSpace I x) x
    ext X hX
    apply injective_g_mdifferentiableAt_vectorField I g x
    ext Z hZ
    simp (disch := fun_prop) [leviCivitaAux, dite_eq_left, leviCivitaAuxOfMDiffAt,
      leviCivitaAuxInner, TensorialAt.mkHom₂_apply, mvfderiv_fun_add,
      mlieBracket_add_left, mlieBracket_add_right,
      PseudoRiemannianMetric.apply_add_right, raiseIndex_apply]
    ring
  leibniz {Y f x} hY hf _ := by
    apply injective_eval_mdifferentiableAt_vectorField I (TangentSpace I x) x
    ext X hX
    apply injective_g_mdifferentiableAt_vectorField I g x
    ext Z hZ
    simp (disch := fun_prop) [leviCivitaAux, dite_eq_left, leviCivitaAuxOfMDiffAt,
      leviCivitaAuxInner, TensorialAt.mkHom₂_apply, mvfderiv_fun_mul,
      mlieBracket_smul_left, mlieBracket_smul_right,
      PseudoRiemannianMetric.apply_add_right, PseudoRiemannianMetric.apply_comm,
      raiseIndex_apply]
    ring

/-- A Levi-Civita connection for `g`. Its value on a vector field that is not differentiable at
`x` is `0`; on differentiable fields it is the unique torsion-free `g`-compatible connection. -/
def leviCivitaConnection : CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun := leviCivitaAux I g
  isCovariantDerivativeOnUniv := isCovariantDerivativeOn_leviCivitaAux I g

theorem leviCivitaConnection_apply
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    g.g x (leviCivitaConnection I g Y x (X x)) (Z x) =
      (d% ⟪Y, Z⟫ x (X x) + d% ⟪Z, X⟫ x (Y x) - d% ⟪X, Y⟫ x (Z x)
        - ⟪Y, VectorField.mlieBracket I X Z⟫ x
        - ⟪Z, VectorField.mlieBracket I Y X⟫ x
        + ⟪X, VectorField.mlieBracket I Z Y⟫ x) / 2 :=
  leviCivitaAux_apply I g hX hY hZ

theorem leviCivitaConnection_apply_right
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    g.g x (X x) (leviCivitaConnection I g Y x (Z x)) =
      (d% ⟪Y, X⟫ x (Z x) + d% ⟪X, Z⟫ x (Y x) - d% ⟪Z, Y⟫ x (X x)
        - ⟪Y, VectorField.mlieBracket I Z X⟫ x
        - ⟪X, VectorField.mlieBracket I Y Z⟫ x
        + ⟪Z, VectorField.mlieBracket I X Y⟫ x) / 2 := by
  rw [PseudoRiemannianMetric.apply_comm]
  exact leviCivitaAux_apply I g hZ hY hX

private lemma metricCompatible_of_mdiff :
    ∀ {x : M} {X Y Z : Π x : M, TangentSpace I x},
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        d% (fun y ↦ g.g y (Y y) (Z y)) x (X x) =
          g.g x (leviCivitaConnection I g Y x (X x)) (Z x) +
            g.g x (Y x) (leviCivitaConnection I g Z x (X x)) := by
  intro x X Y Z hX hY hZ
  -- `apply_comm x v w` is `g v w = g w v`. Mathlib normalises with
  -- `real_inner_comm v w : ⟪w, v⟫ = ⟪v, w⟫`, so the arguments are swapped here.
  simp (disch := fun_prop) [leviCivitaConnection_apply_right,
    fun x w ↦ g.apply_comm x w (Z x), fun x ↦ g.apply_comm x (X x) (Y x),
    mlieBracket_swap (V := Z), mlieBracket_swap (V := Y) (W := X)]
  ring

lemma isLeviCivita_leviCivitaConnection : IsLeviCivita I g (leviCivitaConnection I g) where
  metricCompatible := by
    intro x X Y Z hY hZ
    have hX : MDiffAt (T% (FiberBundle.extend E (X x))) x :=
      mdifferentiableAt_extend I E (X x)
    have h := metricCompatible_of_mdiff I g hX hY hZ
    simpa [FiberBundle.extend_apply_self] using h
  torsionFree := by
    rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y x hX hY
    apply injective_g_mdifferentiableAt_vectorField I g x
    ext Z hZ
    simp (disch := fun_prop) [leviCivitaConnection_apply I,
      mlieBracket_swap (V := Y) (W := X), mlieBracket_swap (V := Z) (W := X),
      mlieBracket_swap (V := Z) (W := Y),
      PseudoRiemannianMetric.apply_comm]
    ring

end existence

section riemannian

open scoped Bundle RealInnerProductSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma isLeviCivita_ofRiemannian_mathlib :
    IsLeviCivita I (ofRiemannian (I := I) (n := 1))
      (CovariantDerivative.leviCivitaConnection I M) where
  metricCompatible := by
    intro x X Y Z hY hZ
    have h := CovariantDerivative.IsMetricCompatible.mvfderiv_inner_eq
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)) X hY hZ
    simpa [ofRiemannian_apply] using h
  torsionFree := CovariantDerivative.torsion_leviCivitaConnection_eq_zero I

/-- On a Riemannian metric, this connection agrees with Mathlib's Levi-Civita connection on
differentiable vector fields. -/
theorem leviCivitaConnection_eq_riemannian {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (X₀ : TangentSpace I x) :
    leviCivitaConnection I (ofRiemannian (I := I) (n := 1)) Y x X₀ =
      CovariantDerivative.leviCivitaConnection I M Y x X₀ :=
  IsLeviCivita.uniqueness
    (isLeviCivita_leviCivitaConnection I (ofRiemannian (I := I) (n := 1)))
    (isLeviCivita_ofRiemannian_mathlib I) hY X₀

end riemannian

/-- The Levi-Civita connection of Minkowski space `ℝ^{1,n}`. -/
def minkowskiLeviCivita (n : ℕ) :
    CovariantDerivative 𝓘(ℝ, MinkowskiSpace n) (MinkowskiSpace n)
      (TangentSpace 𝓘(ℝ, MinkowskiSpace n) : MinkowskiSpace n → Type _) :=
  leviCivitaConnection 𝓘(ℝ, MinkowskiSpace n)
    ((minkowskiMetric n).toPseudoRiemannianMetric.of_le (n' := 1) le_top)

end Unification.PseudoRiemannian

end

#print axioms Unification.PseudoRiemannian.IsLeviCivita.uniqueness
#print axioms Unification.PseudoRiemannian.isLeviCivita_leviCivitaConnection
