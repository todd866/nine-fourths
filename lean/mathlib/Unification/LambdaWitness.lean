import Unification.LambdaOrbits
import Unification.Geometry.ConformallyFlat

/-!
# A region with a cosmological constant

`LambdaOrbits.staticPatch_stable_iff_three` assumes a `StaticPatchLimit` on a region, together with
Einstein's equation with constant `Λ` there. This module constructs both for every `d ≥ 3` and every
real `Λ`, so the two assumptions can be met together with `Λ > 0`.

The metric is `e^{2φ} η` on `ℝ^(d+1)` with `φ(x) = -(Λ / (2 d (d - 1))) η(x, x)`. At the origin the
chart is normal (`normal`), the Ricci tensor is `4 k (n - 1) η` for `n = d + 1` and
`k = Λ / (2 d (d - 1))` (`ricci_at_origin`), which is `(2Λ / (d - 1)) η`, and the scalar curvature has
zero gradient (`scalar_deriv`). The stress-energy is zero.

The region has one point, the origin. Its divergence and exterior derivative are the zero maps, which
is what a one-point region requires, and the radial chart is constant. The potential is the formula of
`LambdaOrbits.canonicalStaticPatch` and is not computed from the metric. The metric is not the de
Sitter metric away from the origin. This is a consistency model of the premises.
-/

noncomputable section

namespace Unification.LambdaWitness

open Matrix Filter Topology
open Unification.Jacobson
open Unification.Geometry
open Unification.Geometry.ConformallyFlat (eφ ev_eφ D_eφ metric D_g gamma_eq rescale σ
  ev_acceleration ev_tangentSquare)
open Unification.Geometry.ConformalFRW (δ eta η_apply δ_self δ_ne eta_sq ev_C)
open Unification.Geometry.ConformalCongruence (coord ev_coord D_coord)
open Unification.MeasuredSpacetime
open Unification.LambdaOrbits
open Unification.OrbitStability

variable {n : ℕ}

/-- `φ(x) = -k η(x, x)`. -/
def quad (n : ℕ) (k : ℝ) : Scalar n := ∑ i, C (-k * eta i) * (coord i * coord i)

theorem quad_zero (k : ℝ) : ev 0 (quad n k) = 0 := by
  simp [quad, ev_coord]

theorem D_quad (k : ℝ) (j : Fin n) : D j (quad n k) = C (-2 * k * eta j) * coord j := by
  apply Subtype.ext; funext x
  change ev x (D j (quad n k)) = ev x (C (-2 * k * eta j) * coord j)
  simp only [quad, map_sum, D_mul, D_const, D_coord, map_add, map_mul, ev_C, zero_mul, zero_add,
    ev_coord]
  rw [Finset.sum_eq_single j]
  · simp only [δ_self]; ring
  · intro b _ hb; simp [δ_ne hb]
  · simp

theorem D_quad_zero (k : ℝ) (j : Fin n) : ev 0 (D j (quad n k)) = 0 := by
  simp [D_quad, ev_coord]

theorem normal (k : ℝ) : NormalAt (metric (quad n k)) 0 where
  metric_at a e := by
    change ev 0 (eφ (quad n k) 2 * C (minkowskiMatrix n a e)) = _
    rw [map_mul, ev_eφ, quad_zero, mul_zero, Real.exp_zero, one_mul, ev_C]
    by_cases h : a = e <;> simp [minkowskiMatrix, sign, h]
  dg_zero i a b := by simp [D_g, D_quad_zero]

theorem gamma_quad (k : ℝ) (a b c : Fin n) : gamma (metric (quad n k)) a b c =
    C (δ a b * (-2 * k * eta c)) * coord c + C (δ a c * (-2 * k * eta b)) * coord b -
      C (minkowskiMatrix n b c * eta a * (-2 * k * eta a)) * coord a := by
  rw [gamma_eq]
  apply Subtype.ext; funext x
  change ev x (C (δ a b) * D c (quad n k) + C (δ a c) * D b (quad n k) -
      C (minkowskiMatrix n b c * eta a) * D a (quad n k)) =
    ev x (C (δ a b * (-2 * k * eta c)) * coord c + C (δ a c * (-2 * k * eta b)) * coord b -
      C (minkowskiMatrix n b c * eta a * (-2 * k * eta a)) * coord a)
  simp only [D_quad, map_add, map_sub, map_mul, ev_C]
  ring

theorem ev_D_gamma (k : ℝ) (i a b c : Fin n) (x : Vec n) :
    ev x (D i (gamma (metric (quad n k)) a b c)) =
      -2 * k * (δ a b * eta c * δ c i + δ a c * eta b * δ b i - δ b c * eta b * δ a i) := by
  rw [gamma_quad]
  simp only [map_add, map_sub, D_mul, D_const, D_coord, map_mul, ev_C, zero_mul, zero_add, η_apply]
  linear_combination (2 * k * δ b c * eta b * δ a i) * eta_sq a

theorem ev_D_D_gamma (k : ℝ) (j i a b c : Fin n) :
    ev 0 (D j (D i (gamma (metric (quad n k)) a b c))) = 0 := by
  simp [gamma_quad, D_mul, D_coord]

/-- The Ricci tensor of `e^{2φ} η` at the origin, with `φ = quad n k`, is `4 k (n - 1) η`. -/
theorem ricci_at_origin (k : ℝ) :
    atPoint 0 (ricci (metric (quad n k))) = (4 * k * ((n : ℝ) - 1)) • minkowskiMatrix n := by
  ext b t
  have hterm : ∀ a : Fin n, ev 0 (riemann (metric (quad n k)) a b a t) =
      -2 * k * (δ a b * (δ b t * eta t) + δ a t * (δ b t * eta b) - δ t b * eta t) -
        -2 * k * (δ a t * (δ b t * eta t) + δ b t * eta b - δ a b * (δ b t * eta b)) := by
    intro a
    simp only [riemann, map_add, map_sub, map_sum, map_mul, gamma_zero (normal k), ev_D_gamma,
      mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
    by_cases hab : a = b <;> by_cases hat : a = t <;> by_cases hbt : b = t <;>
      simp_all [δ, eq_comm]
  have hs : ∀ c : Fin n, ∑ a, δ a c = 1 := by
    intro c; simp [δ]
  simp only [atPoint, ricci, map_sum]
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply,
    smul_eq_mul, η_apply]
  by_cases hbt : b = t
  · subst hbt; simp only [δ_self]; ring
  · simp [δ_ne hbt, δ_ne (Ne.symm hbt)]

/-- The scalar curvature has zero gradient at the origin. -/
theorem scalar_deriv (k : ℝ) (b : Fin n) :
    ev 0 (D b (scalarCurvature (metric (quad n k)))) = 0 := by
  have hinv : ∀ a c : Fin n, ev 0 (D b ((metric (quad n k)).inv a c)) = 0 := by
    intro a c
    change ev 0 (D b (eφ (quad n k) (-2) * C (minkowskiMatrix n a c))) = 0
    simp [D_mul, D_eφ, D_quad_zero]
  have hric : ∀ a c : Fin n, ev 0 (D b (ricci (metric (quad n k)) a c)) = 0 := by
    intro a c
    simp [ricci, riemann, D_mul, ev_D_D_gamma, gamma_zero (normal k)]
  simp [scalarCurvature, D_mul, hinv, hric]

variable [NeZero n]

/-- For a constant null vector `u`, the field `e^{-2φ} u` with `φ = quad n k` is a null geodesic
congruence, and its optical tensor vanishes at the origin. -/
def equilibrium (k : ℝ) (u : Vec n) (hu : IsNull u) :
    Equilibrium (metric (quad n k)) 0 u where
  k := rescale (quad n k) fun a => C (u a)
  tangent := by
    funext a
    change ev 0 (eφ (quad n k) (-2) * C (u a)) = u a
    rw [map_mul, ev_eφ, quad_zero, mul_zero, Real.exp_zero, one_mul, ev_C]
  nonzero := hu.2
  null_near := Eventually.of_forall fun x => by
    change ev x _ = 0
    rw [ev_tangentSquare]
    simp only [ev_C, null_sum hu, mul_zero]
  geodesic a := Eventually.of_forall fun x => by
    change ev x _ = 0
    rw [ev_acceleration]
    simp only [ev_C, D_const, map_zero, mul_zero, Finset.sum_const_zero, null_sum hu, sub_zero]
  screen_zero v _ := by
    have hz : atPoint 0 (deformation (metric (quad n k))
        (rescale (quad n k) fun a => C (u a))) = 0 := by
      ext c i
      simp [atPoint, deformation, rescale, gamma_zero (normal k), D_mul, D_eφ, D_quad_zero]
    exact ⟨0, by rw [hz, Matrix.zero_mulVec, zero_smul]⟩
where
  null_sum {u : Vec n} (hu : IsNull u) : ∑ i, eta i * u i * u i = 0 := by
    have h := hu.1
    simp only [minkowskiForm, dotProduct, Matrix.mulVec, minkowskiMatrix, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold eta
    by_cases hi : i.val = 0 <;> simp [hi]

/-- The one-point region with zero stress-energy and the metric `e^{2φ} η` at the origin,
`φ = quad n k`. The divergence and the exterior derivative are zero maps. -/
def region (n : ℕ) [NeZero n] (k : ℝ) : Region PUnit n where
  metric _ := metric (quad n k)
  origin _ := 0
  normal _ := normal k
  T _ := 0
  div := 0
  extDeriv := 0
  div_in_frame _ b := by
    rw [contracted_bianchi_normal (normal k), scalar_deriv, mul_zero]; rfl
  dtrace_in_frame _ b := by rw [scalar_deriv]; rfl
  conserved := rfl
  div_scalar_metric _ := rfl
  connected_const f _ := ⟨f PUnit.unit, fun _ => rfl⟩

/-- A `MeasurerField` on the region, with every positive scale set to one, zero heat flux and the
congruences of `equilibrium`. -/
def field (n : ℕ) [NeZero n] (k : ℝ) : MeasurerField (region n k) where
  ℓ _ := 1
  ℓ_pos _ := one_pos
  c := 1
  c_pos := one_pos
  η := 1
  η_pos := one_pos
  ħ := 1
  ħ_pos := one_pos
  pencil := 1
  pencil_pos := one_pos
  deltaQ _ _ := 0
  T_symm _ := Matrix.isSymm_zero
  generators _ u hu := equilibrium k u hu
  heat_flux _ u _ := by
    change 0 = _ * (u ⬝ᵥ ((0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u))
    simp

/-- The coefficient `Λ / (2 d (d - 1))` of the conformal factor. It is used for `d ≥ 3`. -/
def coeff (d : ℕ) (Λ : ℝ) : ℝ := Λ / (2 * (d : ℝ) * ((d : ℝ) - 1))

/-- **For `d ≥ 3` and every real `Λ`, the region solves Einstein's equation with cosmological constant
`Λ` and zero stress-energy at its one point.** -/
theorem einstein {d : ℕ} (hd : 3 ≤ d) (Λ κ : ℝ) (x : PUnit) :
    (region (d + 1) (coeff d Λ)).R x -
        ((1 / 2 : ℝ) * minkowskiTrace ((region (d + 1) (coeff d Λ)).R x)) •
          minkowskiMatrix (d + 1) + Λ • minkowskiMatrix (d + 1) =
      κ • (region (d + 1) (coeff d Λ)).T x := by
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hR : (region (d + 1) (coeff d Λ)).R x =
      (2 * Λ / ((d : ℝ) - 1)) • minkowskiMatrix (d + 1) := by
    refine (ricci_at_origin (n := d + 1) (coeff d Λ)).trans ?_
    congr 1
    unfold coeff
    push_cast
    field_simp
    ring
  have hT : (region (d + 1) (coeff d Λ)).T x = 0 := rfl
  have htr : minkowskiTrace ((2 * Λ / ((d : ℝ) - 1)) • minkowskiMatrix (d + 1)) =
      2 * Λ / ((d : ℝ) - 1) * ((d + 1 : ℕ) : ℝ) := by
    rw [← minkowskiTrace_minkowskiMatrix (d + 1)]
    simp [minkowskiTrace, Matrix.trace_smul]
  rw [hR, hT, htr, smul_zero, ← sub_smul,
    ← add_smul]
  convert zero_smul ℝ (minkowskiMatrix (d + 1)) using 2
  push_cast
  field_simp
  ring

/-- **For `d ≥ 3`, the premises of `StaticPatchLimit` hold on this region,** with `sourceMass` and
`unitSphereArea` equal to one, a constant radial chart and the potential of `canonicalStaticPatch`. -/
def patch {d : ℕ} (hd : 3 ≤ d) (Λ : ℝ) :
    StaticPatchLimit d (region (d + 1) (coeff d Λ)) (field (d + 1) (coeff d Λ)) :=
  canonicalStaticPatch hd _ _ (einstein hd Λ _) 1 1 one_pos one_pos (fun _ => PUnit.unit)
    fun _ _ _ => rfl

/-- For `d ≥ 3`, `Λ > 0` and `m > 0`, the potential of `patch` admits a stable circular orbit for some
angular momentum and radius if and only if `d = 3`. -/
theorem patch_stable_iff_three {d : ℕ} (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : 0 < m) :
    (∃ L r : ℝ, IsStableCircularOrbit m L (patch hd Λ).potential r) ↔ d = 3 :=
  staticPatch_stable_iff_three hd (patch hd Λ) hΛ (einstein hd Λ _) hm

end Unification.LambdaWitness

#print axioms Unification.LambdaWitness.D_quad
#print axioms Unification.LambdaWitness.normal
#print axioms Unification.LambdaWitness.gamma_quad
#print axioms Unification.LambdaWitness.ricci_at_origin
#print axioms Unification.LambdaWitness.scalar_deriv
#print axioms Unification.LambdaWitness.equilibrium
#print axioms Unification.LambdaWitness.region
#print axioms Unification.LambdaWitness.field
#print axioms Unification.LambdaWitness.einstein
#print axioms Unification.LambdaWitness.patch
#print axioms Unification.LambdaWitness.patch_stable_iff_three
