import Unification.Geometry

/-!
# Coordinate curvature operator, Ricci trace, and scalar trace

Stages 3 and 4 of `Bridges/LORENTZ_CURVATURE_PLAN.md`, building directly on
`Unification.Geometry` (`Metric`, `gamma`, `riemann`, `ricci`, `scalarCurvature`,
`deformation`, `first_bianchi`, `ricci_symmetric`).

## Conventions and alignment

- **Index order and sign (Physlib #2259 & Mathlib #45069).** The coordinate
  curvature operator is `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z`
  (matching Mathlib #45069's `CovariantDerivative.curvature` operator shape),
  with components `(R(∂_c, ∂_t) Z)^a = ∑_b R^a_{bct} Z^b` matching
  `Unification.Geometry.riemann m a b c t` and Physlib #2259's
  `CoordinateMetric.riemannComp x ρ σ μ ν` under `(a, b, c, t) = (ρ, σ, μ, ν)`
  with no sign flip and no index permutation (see `Bridges/PHYSLIB_RIEMANN_ALIGN.md`).
- **Metric signature.** `Geometry.sign` and `Jacobson.minkowskiMatrix` stay
  mostly-plus `diag(-1, 1, …, 1)`. Flipping `g ↦ -g` (to Physlib's `+---`)
  leaves `gamma`, `riemann`, `curvatureOp`, and `ricci` unchanged, while
  negating `covariantRiemann` and `scalarCurvature`.

## Stage 3 (Coordinate curvature operator)

Defines `covDerivBasis`, `covDeriv`, `lieBracket`, `curvatureComm`, and
`curvatureOp` directly from `Geometry.deformation`, and proves
`curvature_comm_eq_riemann` and `curvatureOp_eq_riemann` across the entire chart
with no `NormalAt` hypothesis.
-/

namespace Unification.Curvature

open Unification.Geometry
open Matrix

noncomputable section

variable {d : ℕ}

/-! ## Stage 3: The coordinate curvature operator -/

/-- The `i`-th constant coordinate basis vector field `∂_i` on `ℝᵈ`. -/
def coordBasis (i : Fin d) : Velocity d :=
  fun j => if j = i then 1 else 0

@[simp] theorem coordBasis_apply (i j : Fin d) :
    coordBasis i j = if j = i then 1 else 0 := rfl

theorem D_coordBasis (u i j : Fin d) : D u (coordBasis i j) = 0 := by
  unfold coordBasis
  split_ifs
  · exact D_const u 1
  · exact D_const u 0

/-- Covariant derivative `∇_{∂_i} k` along a coordinate basis vector, built from
`Geometry.deformation`. -/
def covDerivBasis (m : Metric d) (i : Fin d) (k : Velocity d) : Velocity d :=
  fun a => deformation m k a i

/-- Covariant derivative `∇_X Y` along an arbitrary coordinate vector field `X`. -/
def covDeriv (m : Metric d) (X Y : Velocity d) : Velocity d :=
  fun a => ∑ i, X i * deformation m Y a i

theorem covDeriv_coordBasis (m : Metric d) (i : Fin d) (Y : Velocity d) :
    covDeriv m (coordBasis i) Y = covDerivBasis m i Y := by
  funext a
  simp [covDeriv, covDerivBasis, coordBasis, ite_mul]

/-- Lie bracket `[X, Y]` of coordinate vector fields. -/
def lieBracket (X Y : Velocity d) : Velocity d :=
  fun a => ∑ i, (X i * D i (Y a) - Y i * D i (X a))

/-- Coordinate basis vector fields commute: `[∂_c, ∂_t] = 0`. -/
theorem lieBracket_coordBasis (c t : Fin d) :
    lieBracket (coordBasis c) (coordBasis t) = 0 := by
  funext a
  simp only [lieBracket, D_coordBasis, mul_zero, sub_self, Finset.sum_const_zero]
  rfl

/-- Commutator of coordinate covariant derivatives `[∇_{∂_c}, ∇_{∂_t}] k`.
Because `[∂_c, ∂_t] = 0`, this is the coordinate basis curvature endomorphism. -/
def curvatureComm (m : Metric d) (c t : Fin d) (k : Velocity d) : Velocity d :=
  fun a => covDerivBasis m c (covDerivBasis m t k) a -
    covDerivBasis m t (covDerivBasis m c k) a

/-- Curvature operator `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X,Y]} Z`
on coordinate vector fields (same operator shape as Mathlib #45069). -/
def curvatureOp (m : Metric d) (X Y Z : Velocity d) : Velocity d :=
  fun a =>
    covDeriv m X (covDeriv m Y Z) a -
    covDeriv m Y (covDeriv m X Z) a -
    covDeriv m (lieBracket X Y) Z a

/-- On coordinate basis fields, `curvatureOp` reduces to `curvatureComm`. -/
theorem curvatureOp_coordBasis (m : Metric d) (c t : Fin d) (k : Velocity d) :
    curvatureOp m (coordBasis c) (coordBasis t) k = curvatureComm m c t k := by
  funext a
  simp only [curvatureOp, curvatureComm, covDeriv_coordBasis, lieBracket_coordBasis]
  have hzero : covDeriv m (0 : Velocity d) k a = 0 := by
    simp [covDeriv]
  rw [hzero, sub_zero]

/-- **Stage 3 terminal theorem.** On the entire coordinate chart (with no `NormalAt`
hypothesis), the commutator `[∇_{∂_c}, ∇_{∂_t}] k` equals the action of `Geometry.riemann`
on `k`. -/
theorem curvature_comm_eq_riemann (m : Metric d) (k : Velocity d) (a c t : Fin d) :
    curvatureComm m c t k a = ∑ b, riemann m a b c t * k b := by
  have expand (u v : Fin d) :
      covDerivBasis m u (covDerivBasis m v k) a =
        D u (D v (k a)) +
        ∑ b, (D u (gamma m a v b) * k b + gamma m a v b * D u (k b) +
              gamma m a u b * D v (k b)) +
        ∑ b, (∑ e, gamma m a u e * gamma m e v b) * k b := by
    simp only [covDerivBasis, deformation, map_add, map_sum, D_mul, mul_add,
      Finset.mul_sum, Finset.sum_add_distrib]
    have hswap :
        (∑ e, ∑ b, gamma m a u e * (gamma m e v b * k b)) =
        ∑ b, (∑ e, gamma m a u e * gamma m e v b) * k b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.sum_mul, mul_assoc]
    rw [hswap]
    ring
  unfold curvatureComm
  rw [expand c t, expand t c, D_comm t c (k a)]
  have h1 :
      (∑ b, (D c (gamma m a t b) * k b + gamma m a t b * D c (k b) + gamma m a c b * D t (k b))) -
      (∑ b, (D t (gamma m a c b) * k b + gamma m a c b * D t (k b) + gamma m a t b * D c (k b))) =
      ∑ b, (D c (gamma m a t b) - D t (gamma m a c b)) * k b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h2 :
      (∑ b, (∑ e, gamma m a c e * gamma m e t b) * k b) -
      (∑ b, (∑ e, gamma m a t e * gamma m e c b) * k b) =
      ∑ b, (∑ e, (gamma m a c e * gamma m e t b - gamma m a t e * gamma m e c b)) * k b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by
      rw [← sub_mul, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ b, riemann m a b c t * k b) =
      (∑ b, (D c (gamma m a t b) - D t (gamma m a c b)) * k b) +
      (∑ b, (∑ e, (gamma m a c e * gamma m e t b - gamma m a t e * gamma m e c b)) * k b) := by
    simp only [riemann, add_mul, Finset.sum_add_distrib]
  rw [hsum, ← h1, ← h2]
  ring

/-- Full chart expansion of `curvatureOp m X Y Z`: all derivatives of `X`, `Y`, and `Z`
cancel, establishing `C^∞`-trilinearity (tensoriality) in all three arguments. -/
theorem curvatureOp_eq_riemann (m : Metric d) (X Y Z : Velocity d) (a : Fin d) :
    curvatureOp m X Y Z a = ∑ c, ∑ t, ∑ b, riemann m a b c t * X c * Y t * Z b := by
  have hcov (U V : Velocity d) :
      covDeriv m U (covDeriv m V Z) a =
        (∑ c, ∑ t, U c * D c (V t) * deformation m Z a t) +
        (∑ c, ∑ t, U c * V t * covDerivBasis m c (covDerivBasis m t Z) a) := by
    have hinner (c : Fin d) :
        deformation m (covDeriv m V Z) a c =
          (∑ t, D c (V t) * deformation m Z a t) +
          (∑ t, V t * covDerivBasis m c (covDerivBasis m t Z) a) := by
      have hswap :
          (∑ e, ∑ t, gamma m a c e * (V t * deformation m Z e t)) =
          ∑ t, V t * ∑ e, gamma m a c e * deformation m Z e t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
      have hsplit :
          (∑ t, V t * (D c (deformation m Z a t) + ∑ e, gamma m a c e * deformation m Z e t)) =
          (∑ t, V t * D c (deformation m Z a t)) +
          (∑ t, V t * ∑ e, gamma m a c e * deformation m Z e t) := by
        simp only [mul_add, Finset.sum_add_distrib]
      change D c (∑ t, V t * deformation m Z a t) +
          ∑ e, gamma m a c e * (∑ t, V t * deformation m Z e t) =
        (∑ t, D c (V t) * deformation m Z a t) +
        (∑ t, V t * (D c (deformation m Z a t) + ∑ e, gamma m a c e * deformation m Z e t))
      simp only [map_sum, D_mul, Finset.mul_sum, Finset.sum_add_distrib]
      rw [hswap, hsplit]
      ring
    simp only [covDeriv, hinner, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1 <;>
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  have hbr :
      covDeriv m (lieBracket X Y) Z a =
        (∑ c, ∑ t, X c * D c (Y t) * deformation m Z a t) -
        (∑ c, ∑ t, Y c * D c (X t) * deformation m Z a t) := by
    simp only [covDeriv, lieBracket, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun t c => X c * D c (Y t) * deformation m Z a t),
        Finset.sum_comm (f := fun t c => Y c * D c (X t) * deformation m Z a t)]
  have hcomm :
      (∑ c, ∑ t, X c * Y t * covDerivBasis m c (covDerivBasis m t Z) a) -
      (∑ c, ∑ t, Y c * X t * covDerivBasis m c (covDerivBasis m t Z) a) =
      ∑ c, ∑ t, X c * Y t * curvatureComm m c t Z a := by
    rw [Finset.sum_comm (f := fun c t => Y c * X t * covDerivBasis m c (covDerivBasis m t Z) a)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold curvatureComm
    ring
  unfold curvatureOp
  rw [hcov X Y, hcov Y X, hbr]
  have hcancel :
      ((∑ c, ∑ t, X c * D c (Y t) * deformation m Z a t) +
        (∑ c, ∑ t, X c * Y t * covDerivBasis m c (covDerivBasis m t Z) a)) -
      ((∑ c, ∑ t, Y c * D c (X t) * deformation m Z a t) +
        (∑ c, ∑ t, Y c * X t * covDerivBasis m c (covDerivBasis m t Z) a)) -
      ((∑ c, ∑ t, X c * D c (Y t) * deformation m Z a t) -
        (∑ c, ∑ t, Y c * D c (X t) * deformation m Z a t)) =
      (∑ c, ∑ t, X c * Y t * covDerivBasis m c (covDerivBasis m t Z) a) -
      (∑ c, ∑ t, Y c * X t * covDerivBasis m c (covDerivBasis m t Z) a) := by ring
  rw [hcancel, hcomm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
  rw [curvature_comm_eq_riemann, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Antisymmetry `R(X, Y) Z = -R(Y, X) Z` of the coordinate curvature operator. -/
theorem curvatureOp_skew (m : Metric d) (X Y Z : Velocity d) :
    curvatureOp m X Y Z = -curvatureOp m Y X Z := by
  funext a
  simp only [Pi.neg_apply, curvatureOp_eq_riemann]
  rw [Finset.sum_comm (f := fun c t => ∑ b, riemann m a b c t * Y c * X t * Z b)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [riemann_skew m a b c t]
  ring

/-- Algebraic first Bianchi identity for the coordinate curvature operator, reusing
`Geometry.first_bianchi`. -/
theorem curvatureOp_first_bianchi (m : Metric d) (X Y Z : Velocity d) :
    curvatureOp m X Y Z + curvatureOp m Y Z X + curvatureOp m Z X Y = 0 := by
  funext a
  simp only [Pi.add_apply, Pi.zero_apply, curvatureOp_eq_riemann]
  have h2 :
      (∑ c, ∑ t, ∑ b, riemann m a b c t * Y c * Z t * X b) =
      ∑ c, ∑ t, ∑ b, riemann m a c t b * X c * Y t * Z b := by
    conv_lhs =>
      arg 2; ext c
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have h3 :
      (∑ c, ∑ t, ∑ b, riemann m a b c t * Z c * X t * Y b) =
      ∑ c, ∑ t, ∑ b, riemann m a t b c * X c * Y t * Z b := by
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext c
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun b _ => by ring
  rw [h2, h3]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun t _ =>
    Finset.sum_eq_zero fun b _ => ?_
  have hb := first_bianchi m a b c t
  linear_combination (X c * Y t * Z b) * hb

/-- At a normal point, the diagonal component of `curvatureComm` reproduces
`Geometry.deformation_commutator`. -/
theorem curvature_comm_normal_eq_deformation_commutator {m : Metric d} {p : Vec d}
    (n : NormalAt m p) (k : Velocity d) (a i : Fin d) :
    ev p (curvatureComm m a i k a) =
      ev p (D a (deformation m k a i)) - ev p (D i (deformation m k a a)) := by
  rw [curvature_comm_eq_riemann, map_sum]
  simp only [map_mul]
  exact (deformation_commutator n k a i).symm

/-! ## Stage 4: Ricci and scalar curvature as traces of the curvature operator -/

/-- The `Scalar d`-linear endomorphism `X ↦ R(X, Y) Z` on coordinate vector fields.
Tensoriality in `X` (linearity over `Scalar d`, not merely `ℝ`) follows from
`curvatureOp_eq_riemann`. Neither `FiniteDimensional` nor positivity is used. -/
def curvatureEndo (m : Metric d) (Y Z : Velocity d) : Velocity d →ₗ[Scalar d] Velocity d where
  toFun X := curvatureOp m X Y Z
  map_add' X₁ X₂ := by
    funext a
    simp only [Pi.add_apply, curvatureOp_eq_riemann]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' f X := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, curvatureOp_eq_riemann,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun b _ => by ring

/-- Ricci curvature defined as the trace of the curvature endomorphism `X ↦ R(X, Y) Z`:
the sum of the `a`-components of `R(e_a, Y) Z` on the standard coordinate basis. -/
def ricciTrace (m : Metric d) (Y Z : Velocity d) : Scalar d :=
  ∑ a, curvatureOp m (coordBasis a) Y Z a

/-- `ricciTrace m Y Z` is the matrix trace of `curvatureEndo m Y Z` in the coordinate basis. -/
theorem ricciTrace_eq_endo_matrix_trace (m : Metric d) (Y Z : Velocity d) :
    ricciTrace m Y Z =
      (Matrix.of fun a c => curvatureEndo m Y Z (coordBasis c) a).trace := by
  simp [ricciTrace, curvatureEndo, Matrix.trace, Matrix.diag]

/-- Matrix of coordinate components of `ricciTrace`: entry `(b, t)` is the trace of
`X ↦ R(X, ∂_t) ∂_b`, which contracts the first and third slots of `R^a_{bct}`. -/
def ricciTraceTensor (m : Metric d) : Tensor d :=
  fun b t => ricciTrace m (coordBasis t) (coordBasis b)

/-- **Stage 4 (Ricci trace comparison).** On coordinate basis vectors, `ricciTrace` equals
`Geometry.ricci`, proved via `curvature_comm_eq_riemann` (not `rfl`). -/
theorem ricci_trace_eq (m : Metric d) : ricciTraceTensor m = ricci m := by
  apply Matrix.ext
  intro b t
  change (∑ a, curvatureOp m (coordBasis a) (coordBasis t) (coordBasis b) a) =
    ∑ a, riemann m a b a t
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [curvatureOp_coordBasis, curvature_comm_eq_riemann]
  simp [coordBasis, mul_ite]

/-- Bilinear expansion of `ricciTrace m Y Z` in terms of `Geometry.ricci`. -/
theorem ricciTrace_eq_bilinear (m : Metric d) (Y Z : Velocity d) :
    ricciTrace m Y Z = ∑ b, ∑ t, ricci m b t * Z b * Y t := by
  unfold ricciTrace
  simp only [curvatureOp_eq_riemann]
  have hterm (a : Fin d) :
      (∑ c, ∑ t, ∑ b, riemann m a b c t * coordBasis a c * Y t * Z b) =
      ∑ t, ∑ b, riemann m a b a t * Z b * Y t := by
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [coordBasis, ite_true, mul_one]
      ring
    · intro c _ hca
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun b _ => ?_
      simp [coordBasis, hca]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext t
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [ricci, Finset.sum_mul]

/-- **Stage 4 (Symmetry of Ricci trace).** Transport of `Geometry.ricci_symmetric` along
`ricci_trace_eq`. -/
theorem ricci_trace_symm (m : Metric d) : (ricciTraceTensor m).IsSymm := by
  rw [ricci_trace_eq]
  exact ricci_symmetric m

/-- Bilinear symmetry `ricciTrace m Y Z = ricciTrace m Z Y` for arbitrary vector fields. -/
theorem ricciTrace_symm (m : Metric d) (Y Z : Velocity d) :
    ricciTrace m Y Z = ricciTrace m Z Y := by
  rw [ricciTrace_eq_bilinear, ricciTrace_eq_bilinear]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  have hsym : ricci m t b = ricci m b t := congrFun (congrFun (ricci_symmetric m).eq b) t
  rw [hsym]
  ring

/-- Because `ricciTrace` is symmetric, both basis orders `(∂_b, ∂_t)` and `(∂_t, ∂_b)`
equal `Geometry.ricci m b t`. -/
theorem ricciTrace_coordBasis_eq (m : Metric d) (b t : Fin d) :
    ricciTrace m (coordBasis b) (coordBasis t) = ricci m b t := by
  rw [ricciTrace_symm]
  exact congrFun (congrFun (ricci_trace_eq m) b) t

/-- Pointwise quadratic form `k^a k^b R_{ab}` computed from `ricciTrace`, matching
the Raychaudhuri / Jacobson input at every point. -/
theorem ricciTrace_quad_atPoint (m : Metric d) (p : Vec d) (k : Velocity d) :
    ev p (ricciTrace m k k) = value p k ⬝ᵥ (atPoint p (ricci m) *ᵥ value p k) := by
  rw [ricciTrace_eq_bilinear]
  simp only [map_sum, map_mul, dotProduct, Matrix.mulVec, value, atPoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring

/-- Scalar curvature defined as the `Metric.inv` trace of `ricciTrace`. -/
def scalarTrace (m : Metric d) : Scalar d :=
  ∑ a, ∑ b, m.inv a b * ricciTrace m (coordBasis b) (coordBasis a)

/-- `scalarTrace` is independent of the argument order of `ricciTrace`. -/
theorem scalarTrace_eq_sum_symm (m : Metric d) :
    scalarTrace m = ∑ a, ∑ b, m.inv a b * ricciTrace m (coordBasis a) (coordBasis b) := by
  unfold scalarTrace
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ricciTrace_symm]

/-- **Stage 4 terminal theorem.** The `Metric.inv` trace of `ricciTrace` equals
`Geometry.scalarCurvature` across the entire chart. -/
theorem scalar_trace_eq (m : Metric d) : scalarTrace m = scalarCurvature m := by
  unfold scalarTrace scalarCurvature
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun (ricci_trace_eq m) a) b
  change m.inv a b * ricciTraceTensor m a b = m.inv a b * ricci m a b
  rw [h]

/-- At a point, the matrix of `ricciTraceTensor` is symmetric. -/
theorem ricciTrace_atPoint_symm (m : Metric d) (p : Vec d) :
    (atPoint p (ricciTraceTensor m)).IsSymm := by
  rw [ricci_trace_eq]
  exact ricci_at_symmetric m p

/-- At a normal point, `scalarTrace` agrees with `Jacobson.minkowskiTrace` of the
frame Ricci matrix. -/
theorem scalarTrace_at_normal {m : Metric d} {p : Vec d} (n : NormalAt m p) :
    ev p (scalarTrace m) = Unification.Jacobson.minkowskiTrace (atPoint p (ricciTraceTensor m)) := by
  rw [scalar_trace_eq, ricci_trace_eq]
  exact scalar_eq_frame_trace n

/-- Einstein tensor formed directly from the computed curvature traces `ricciTraceTensor`
and `scalarTrace`. -/
def einsteinTrace (m : Metric d) : Tensor d :=
  fun a b => ricciTraceTensor m a b - C (1/2) * scalarTrace m * m.g a b

theorem einsteinTrace_eq (m : Metric d) : einsteinTrace m = einsteinTensor m := by
  ext a b
  unfold einsteinTrace einsteinTensor
  rw [ricci_trace_eq, scalar_trace_eq]

/-- Across the entire coordinate chart (with no `NormalAt` hypothesis), the divergence
of `einsteinTrace` vanishes via `Geometry.einstein_divergence_zero_chart`. -/
theorem einsteinTrace_divergence_zero (m : Metric d) (b : Fin d) :
    divTensor m (einsteinTrace m) b = 0 := by
  rw [einsteinTrace_eq]
  exact einstein_divergence_zero_chart m b

/-- At a normal point, the divergence of `einsteinTrace` vanishes via canonical
`Geometry.einstein_divergence_zero`. -/
theorem einsteinTrace_divergence_zero_normal {m : Metric d} {p : Vec d}
    (n : NormalAt m p) (b : Fin d) :
    ev p (divTensor m (einsteinTrace m) b) = 0 := by
  rw [einsteinTrace_eq]
  exact einstein_divergence_zero n b

end
end Unification.Curvature

#print axioms Unification.Curvature.covDeriv_coordBasis
#print axioms Unification.Curvature.lieBracket_coordBasis
#print axioms Unification.Curvature.curvatureOp_coordBasis
#print axioms Unification.Curvature.curvature_comm_eq_riemann
#print axioms Unification.Curvature.curvatureOp_eq_riemann
#print axioms Unification.Curvature.curvatureOp_skew
#print axioms Unification.Curvature.curvatureOp_first_bianchi
#print axioms Unification.Curvature.curvature_comm_normal_eq_deformation_commutator
#print axioms Unification.Curvature.ricciTrace_eq_endo_matrix_trace
#print axioms Unification.Curvature.ricci_trace_eq
#print axioms Unification.Curvature.ricciTrace_eq_bilinear
#print axioms Unification.Curvature.ricci_trace_symm
#print axioms Unification.Curvature.ricciTrace_symm
#print axioms Unification.Curvature.ricciTrace_coordBasis_eq
#print axioms Unification.Curvature.ricciTrace_quad_atPoint
#print axioms Unification.Curvature.scalarTrace_eq_sum_symm
#print axioms Unification.Curvature.scalar_trace_eq
#print axioms Unification.Curvature.ricciTrace_atPoint_symm
#print axioms Unification.Curvature.scalarTrace_at_normal
#print axioms Unification.Curvature.einsteinTrace_eq
#print axioms Unification.Curvature.einsteinTrace_divergence_zero
#print axioms Unification.Curvature.einsteinTrace_divergence_zero_normal
