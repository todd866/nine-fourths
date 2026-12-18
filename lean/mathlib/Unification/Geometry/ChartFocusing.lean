import Unification.Geometry
import Unification.Geometry.FieldRegion

/-!
# Raychaudhuri focusing in an arbitrary chart

`Geometry.raychaudhuri_focusing` is proved at a point where the chart is normal
(`NormalAt`: `g(p) = η`, `∂g(p) = 0`), so the Christoffel symbols vanish there. Here the same
statement is proved in any chart of any `Geometry.Metric`, with the Christoffel symbols kept.

**THEOREMS.**
* `expansion_transport_chart`: for any smooth velocity field `k`, as an identity of smooth
  scalars on the whole chart,
  `∇_a (k^i ∇_i k^a) = k^i ∂_i θ + B^a_i B^i_a + R_{bt} k^b k^t`, with `B^a_i = ∇_i k^a`,
  `θ = B^a_a` and `∇_a V^a = ∂_a V^a + Γ^a_{ab} V^b`.
* `metric_deformation_eq`: `g_{ab} k^a B^b_i = ½ ∂_i (g_{ab} k^a k^b)`.
* `ChartEquilibrium`: a congruence through `p` with tangent `u`, null and affinely geodesic on
  a neighbourhood of `p`, whose optical map vanishes on the screen `u^⊥/⟨u⟩` of the metric at `p`.
* `raychaudhuri_focusing_chart`: for such a congruence, `θ(p) = 0` and
  `dθ/dλ (p) = −R_{ab} u^a u^b`, with `R` the coordinate Ricci tensor of `Geometry.ricci`.
* `Equilibrium.toChart`: at a normal point the existing `Equilibrium` is a `ChartEquilibrium`,
  so `raychaudhuri_focusing` is the special case.

**A local horizon from light rays (general).** `PointFrame`: an orthonormal frame at `p`
(`Eᵀ g(p) E = η`); `PointFrame.ricci = Eᵀ R(p) E`.
* `congruenceDeltaA`: the area change read from a congruence, `−c dθ/dλ (p)`.
* `deltaA_from_congruence`: it equals `c û·R̂ û` on every null frame direction `û`.
* `integrated_area_chart`: it is the integral over the pencil `λ ∈ [−L, 0]` of the first-order
  expansion `θ(p) + λ dθ/dλ(p)`, with `c = L²/2 = ∫(−λ) dλ` (unit cross section).
* `congruenceHorizon`: a `HorizonGeometry` whose `R` is the frame Ricci tensor and whose `δA` is
  `congruenceDeltaA`; its field `raychaudhuri_area` is the theorem above, not a definition.
* `congruenceField`, `congruence_clausius_iff_einstein`: for any region of admissible fields whose
  `R` is, point by point, the frame Ricci tensor of a metric chart with equilibrium congruences,
  Clausius with `δA` from the light rays holds at every point exactly when Einstein's equation does.

**NAMED HYPOTHESIS.** `EquilibriumCongruences m p F`: an equilibrium null congruence through `p`
for every null frame direction. Its existence for a general metric is NOT SHOWN here (it needs a
local solution of the eikonal equation with prescribed second derivatives at `p`, smooth on the
chart); it is constructed for `e^{2x⁰} η` in `Geometry.ConformalCongruence`.
-/

namespace Unification.Geometry

open Matrix Unification.Jacobson
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-! ## The transport identity in any chart -/

section Transport

variable (m : Metric d) (k : Velocity d)

local notation "G" => gamma m
local notation "B" => deformation m k

/-- One term of `∂_a (k^i B^a_i)`: commuting the partials leaves the curvature, plus connection
terms that a normal chart would remove. -/
theorem term_chart (a i : Fin d) :
    D a (k i * B a i) =
      D a (k i) * B a i + k i * D i (B a a) + k i * ∑ b, riemann m a b a i * k b +
        k i * ((∑ b, (G a i b * D a (k b) - G a a b * D i (k b))) -
          ∑ b, ∑ e, (G a a e * G e i b - G a i e * G e a b) * k b) := by
  simp only [deformation, D_mul, map_add, map_sum, riemann, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, D_comm i a]
  ring

/-- **THEOREM** (the transport identity in any chart). For any smooth velocity field `k`,
`∂_a A^a + Γ^a_{ab} A^b = k^i ∂_i θ + B^a_i B^i_a + R_{bt} k^b k^t`, where `A^a = k^i B^a_i` is the
acceleration, `B^a_i = ∇_i k^a` and `θ = B^a_a`. An identity of smooth scalars on the whole
chart; no point is special. -/
theorem expansion_transport_chart :
    (∑ a, D a (acceleration m k a)) + (∑ a, ∑ b, G a a b * acceleration m k b) =
      along k (expansion m k) + (∑ a, ∑ i, B a i * B i a) +
        ∑ b, ∑ t, ricci m b t * k b * k t := by
  have h1 : (∑ a, D a (acceleration m k a)) = ∑ a, ∑ i, D a (k i * B a i) := by
    simp [acceleration, map_sum]
  have hT2 : (∑ a, ∑ i, k i * D i (B a a)) = along k (expansion m k) := by
    rw [Finset.sum_comm]
    simp [along, expansion, Matrix.trace, Matrix.diag, map_sum, Finset.mul_sum]
  have hT3 : (∑ a, ∑ i, k i * ∑ b, riemann m a b a i * k b) =
      ∑ b, ∑ t, ricci m b t * k b * k t := by
    simp only [ricci, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun a _ => ?_
    ring
  have hT4 : (∑ a, ∑ i, k i * ((∑ b, (G a i b * D a (k b) - G a a b * D i (k b))) -
      ∑ b, ∑ e, (G a a e * G e i b - G a i e * G e a b) * k b)) =
      (∑ a, ∑ i, ∑ b, k i * (G a i b * D a (k b))) -
        (∑ a, ∑ i, ∑ b, k i * (G a a b * D i (k b))) -
        ((∑ a, ∑ i, ∑ b, ∑ e, k i * (G a a e * G e i b * k b)) -
          ∑ a, ∑ i, ∑ b, ∑ e, k i * (G a i e * G e a b * k b)) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, sub_mul]
  have hacc1 : (∑ a, ∑ b, ∑ i, G a a b * (k i * D i (k b))) =
      ∑ a, ∑ i, ∑ b, k i * (G a a b * D i (k b)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hacc2 : (∑ a, ∑ b, ∑ i, ∑ e, G a a b * (k i * (G b i e * k e))) =
      ∑ a, ∑ i, ∑ b, ∑ e, k i * (G a a e * G e i b * k b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  have hacc : (∑ a, ∑ b, G a a b * acceleration m k b) =
      (∑ a, ∑ b, ∑ i, G a a b * (k i * D i (k b))) +
        ∑ a, ∑ b, ∑ i, ∑ e, G a a b * (k i * (G b i e * k e)) := by
    simp only [acceleration, deformation, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have split : ∀ a i, B a i * B i a = D a (k i) * B a i +
      ((∑ c, D i (k a) * (G i a c * k c)) + ∑ c, ∑ e, (G a i e * k e) * (G i a c * k c)) := by
    intro a i
    simp only [deformation, Finset.mul_sum, Finset.sum_mul, add_mul, mul_add,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => G a i y * k y * (G i a x * k x))]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hBB1 : (∑ a, ∑ i, ∑ c, D i (k a) * (G i a c * k c)) =
      ∑ a, ∑ i, ∑ b, k i * (G a i b * D a (k b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    rw [gamma_symm m i c a]
    ring
  have hBB2 : (∑ a, ∑ i, ∑ c, ∑ e, (G a i e * k e) * (G i a c * k c)) =
      ∑ a, ∑ i, ∑ b, ∑ e, k i * (G a i e * G e a b * k b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm,
      Finset.sum_congr rfl fun e _ => Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun i _ => ?_
    rw [gamma_symm m a e i]
    ring
  have hBB : (∑ a, ∑ i, B a i * B i a) = (∑ a, ∑ i, D a (k i) * B a i) +
      (∑ a, ∑ i, ∑ c, D i (k a) * (G i a c * k c)) +
        ∑ a, ∑ i, ∑ c, ∑ e, (G a i e * k e) * (G i a c * k c) := by
    simp only [split, Finset.sum_add_distrib, add_assoc]
  have hL : (∑ a, ∑ i, D a (k i * B a i)) =
      (∑ a, ∑ i, D a (k i) * B a i) + (∑ a, ∑ i, k i * D i (B a a)) +
        (∑ a, ∑ i, k i * ∑ b, riemann m a b a i * k b) +
        ∑ a, ∑ i, k i * ((∑ b, (G a i b * D a (k b) - G a a b * D i (k b))) -
          ∑ b, ∑ e, (G a a e * G e i b - G a i e * G e a b) * k b) := by
    simp only [term_chart, Finset.sum_add_distrib]
  rw [h1, hL, hT2, hT3, hT4, hacc, hacc1, hacc2, hBB, hBB1, hBB2]
  ring

/-- **THEOREM**. `2 g_{ab} k^a B^b_i = ∂_i (g_{ab} k^a k^b)` on the whole chart: the image of the
velocity gradient is orthogonal to `k` wherever `k` stays null. -/
theorem metric_deformation_eq (i : Fin d) :
    (∑ a, ∑ b, m.g a b * k a * B b i) + (∑ a, ∑ b, m.g a b * k a * B b i) =
      D i (tangentSquare m k) := by
  have hfirst : (∑ a, ∑ b, m.g a b * k a * (∑ c, G b i c * k c)) =
      ∑ a, ∑ c, firstKind m a i c * k a * k c := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [← g_mul_gamma m a i]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hswap : (∑ a, ∑ c, firstKind m a i c * k a * k c) =
      ∑ a, ∑ c, firstKind m c i a * k a * k c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have hsum : (∑ a, ∑ c, firstKind m a i c * k a * k c) +
      (∑ a, ∑ c, firstKind m c i a * k a * k c) = ∑ a, ∑ c, D i (m.g a c) * k a * k c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← firstKind_add_swap m a c i]
    ring
  have hsym : (∑ a, ∑ b, m.g a b * D i (k a) * k b) = ∑ a, ∑ b, m.g a b * k a * D i (k b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [m.symm b a]
    ring
  have hD : D i (tangentSquare m k) = (∑ a, ∑ b, D i (m.g a b) * k a * k b) +
      (∑ a, ∑ b, m.g a b * D i (k a) * k b) + ∑ a, ∑ b, m.g a b * k a * D i (k b) := by
    simp only [tangentSquare, map_sum, D_mul, Finset.sum_add_distrib, add_mul]
  have hL : (∑ a, ∑ b, m.g a b * k a * B b i) = (∑ a, ∑ b, m.g a b * k a * D i (k b)) +
      ∑ a, ∑ b, m.g a b * k a * (∑ c, G b i c * k c) := by
    simp only [deformation, mul_add, Finset.sum_add_distrib]
  rw [hD, hsym, hL, hfirst]
  nth_rewrite 2 [hswap]
  rw [← hsum]
  ring

end Transport

/-! ## Equilibrium congruences in any chart -/

/-- The metric's bilinear form at `p` in the chart: `g_{ab}(p) u^a v^b`. -/
def metricForm (m : Metric d) (p : Vec d) (u v : Vec d) : ℝ := u ⬝ᵥ (atPoint p m.g *ᵥ v)

/-- **Equilibrium null congruence in an arbitrary chart** (Jacobson 1995). A smooth velocity
field `k` through `p` with tangent `u`, null and affinely geodesic on a neighbourhood of `p`, whose
optical map vanishes on the screen `u^⊥/⟨u⟩` of the metric at `p` (zero expansion, shear and
twist). `Equilibrium` is the same with the screen taken in a normal chart. -/
structure ChartEquilibrium (m : Metric d) (p : Vec d) (u : Vec d) where
  k : Velocity d
  tangent : value p k = u
  nonzero : u ≠ 0
  /-- The congruence is null near `p`. -/
  null_near : (tangentSquare m k).val =ᶠ[𝓝 p] 0
  /-- Affine geodesic equation on a neighbourhood of `p`. -/
  geodesic : ∀ a, (acceleration m k a).val =ᶠ[𝓝 p] 0
  /-- Zero optical map on the screen at `p`: `B v ∈ ⟨u⟩` for every `v ⊥_g u`. -/
  screen_zero : ∀ v, metricForm m p u v = 0 → ∃ t : ℝ, atPoint p (deformation m k) *ᵥ v = t • u

variable {m : Metric d} {p : Vec d}

/-- **THEOREM**. Differentiating nullity: `g(p)(u, B v) = 0` for every `v`. -/
theorem deformation_perpendicular_chart {u : Vec d} (q : ChartEquilibrium m p u) (v : Vec d) :
    metricForm m p u (atPoint p (deformation m q.k) *ᵥ v) = 0 := by
  have col (i : Fin d) : ∑ a, ∑ b, ev p (m.g a b) * ev p (q.k a) *
      ev p (deformation m q.k b i) = 0 := by
    have h := congrArg (ev p) (metric_deformation_eq m q.k i)
    rw [partial_zero_of_germ q.null_near i] at h
    simp only [map_add, map_sum, map_mul] at h
    linarith
  suffices hv : metricForm m p (value p q.k) (atPoint p (deformation m q.k) *ᵥ v) = 0 by
    rwa [q.tangent] at hv
  unfold metricForm
  simp only [dotProduct, Matrix.mulVec, value, atPoint, Finset.mul_sum]
  have : ∀ a, ∑ b, ∑ i, ev p (q.k a) * (ev p (m.g a b) * (ev p (deformation m q.k b i) * v i)) =
      ∑ i, v i * ∑ b, ev p (m.g a b) * ev p (q.k a) * ev p (deformation m q.k b i) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, col, mul_zero, Finset.sum_const_zero]

/-- The optical map annihilates the tangent at `p` (the geodesic equation at `p`). -/
theorem deformation_tangent_chart {u : Vec d} (q : ChartEquilibrium m p u) :
    atPoint p (deformation m q.k) *ᵥ u = 0 := by
  suffices hv : atPoint p (deformation m q.k) *ᵥ value p q.k = 0 by rwa [q.tangent] at hv
  funext a
  have h := (q.geodesic a).self_of_nhds
  change ev p (acceleration m q.k a) = 0 at h
  simpa [acceleration, atPoint, value, Matrix.mulVec, dotProduct, mul_comm] using h

/-- **THEOREM**. The optical map is nilpotent: `B³ = 0` along the flag `V → u^⊥ → ⟨u⟩ → 0`. -/
theorem optical_cube_zero_chart {u : Vec d} (q : ChartEquilibrium m p u) :
    (atPoint p (deformation m q.k)) ^ 3 = 0 := by
  let Bp := atPoint p (deformation m q.k)
  have hBu : Bp *ᵥ u = 0 := deformation_tangent_chart q
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨t, ht⟩ := q.screen_zero (Bp *ᵥ v) (deformation_perpendicular_chart q v)
  change Bp ^ 3 *ᵥ v = (0 : Matrix _ _ ℝ) *ᵥ v
  rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ht,
    Matrix.mulVec_smul, hBu, smul_zero, Matrix.zero_mulVec]

/-- **THEOREM**. Zero expansion at `p`: `θ(p) = 0`. -/
theorem expansion_zero_chart {u : Vec d} (q : ChartEquilibrium m p u) :
    ev p (expansion m q.k) = 0 := by
  have h := (Matrix.isNilpotent_trace_of_isNilpotent ⟨3, optical_cube_zero_chart q⟩).eq_zero
  simpa [expansion, Matrix.trace, Matrix.diag, atPoint] using h

/-- **THEOREM** (Raychaudhuri focusing in any chart). For an equilibrium null congruence through
`p` with tangent `u`, `dθ/dλ (p) = −R_{ab}(p) u^a u^b`, with `R` the coordinate Ricci tensor
`Geometry.ricci` of the same chart. -/
theorem raychaudhuri_focusing_chart {u : Vec d} (q : ChartEquilibrium m p u) :
    ev p (along q.k (expansion m q.k)) = -(u ⬝ᵥ (atPoint p (ricci m) *ᵥ u)) := by
  let Bp := atPoint p (deformation m q.k)
  have nil : IsNilpotent (Bp * Bp) := by
    refine ⟨3, ?_⟩
    rw [← pow_two, ← pow_mul, Nat.mul_comm 2 3, pow_mul,
      show Bp ^ 3 = 0 from optical_cube_zero_chart q, zero_pow (by decide : 2 ≠ 0)]
  have ht : (Bp * Bp).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have h := congrArg (ev p) (expansion_transport_chart m q.k)
  have hacc : ∀ b, ev p (acceleration m q.k b) = 0 := fun b => (q.geodesic b).self_of_nhds
  have hdacc : ∀ a, ev p (D a (acceleration m q.k a)) = 0 :=
    fun a => partial_zero_of_germ (q.geodesic a) a
  simp only [map_add, map_sum, map_mul, hacc, hdacc, mul_zero, Finset.sum_const_zero,
    zero_add] at h
  have htr : (∑ a, ∑ i, ev p (deformation m q.k a i) * ev p (deformation m q.k i a)) =
      (Bp * Bp).trace := by
    simp [Bp, Matrix.trace, Matrix.diag, Matrix.mul_apply, atPoint]
  have hric : (∑ b, ∑ t, ev p (ricci m b t) * ev p (q.k b) * ev p (q.k t)) =
      u ⬝ᵥ (atPoint p (ricci m) *ᵥ u) := by
    suffices hv : (∑ b, ∑ t, ev p (ricci m b t) * ev p (q.k b) * ev p (q.k t)) =
        value p q.k ⬝ᵥ (atPoint p (ricci m) *ᵥ value p q.k) by rwa [q.tangent] at hv
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, value, atPoint]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [htr, ht, hric] at h
  linarith

/-- **CONSTRUCTION**. At a normal point an `Equilibrium` congruence is a `ChartEquilibrium`: there the
metric's form at `p` is the Minkowski form, so the two screens agree. -/
def Equilibrium.toChart {u : Vec d} (n : NormalAt m p) (q : Equilibrium m p u) :
    ChartEquilibrium m p u where
  k := q.k
  tangent := q.tangent
  nonzero := q.nonzero
  null_near := q.null_near
  geodesic := q.geodesic
  screen_zero v hv := q.screen_zero v (by
    have : atPoint p m.g = minkowskiMatrix d := by
      ext a b
      simp only [atPoint, n.metric_at, minkowskiMatrix, Matrix.diagonal_apply, sign]
    rwa [metricForm, this] at hv)

/-! ## A local horizon whose area change is the focusing of its congruences -/

/-- An orthonormal frame at `p`: the columns of `E` are coordinate components of frame vectors,
and `Eᵀ g(p) E = η`. A frame vector with components `û` has coordinate components `E û`. -/
structure PointFrame (m : Metric d) (p : Vec d) where
  E : Matrix (Fin d) (Fin d) ℝ
  orthonormal : Eᵀ * atPoint p m.g * E = minkowskiMatrix d

/-- The Ricci tensor in the frame: `R̂ = Eᵀ R(p) E`. -/
def PointFrame.ricci (F : PointFrame m p) : Matrix (Fin d) (Fin d) ℝ :=
  F.Eᵀ * atPoint p (Geometry.ricci m) * F.E

theorem quad_frame (E M : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) :
    (E *ᵥ v) ⬝ᵥ (M *ᵥ (E *ᵥ v)) = v ⬝ᵥ ((Eᵀ * M * E) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm]

/-- **THEOREM**. The metric's form on frame vectors is the Minkowski form: `E û` is null for `g(p)`
exactly when `û` is null for `η`. -/
theorem PointFrame.metricForm_frame (F : PointFrame m p) (v : Vec d) :
    metricForm m p (F.E *ᵥ v) (F.E *ᵥ v) = minkowskiForm v v := by
  unfold metricForm minkowskiForm
  rw [quad_frame, F.orthonormal]

theorem PointFrame.ricci_symm (F : PointFrame m p) : F.ricci.IsSymm := by
  unfold PointFrame.ricci
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (ricci_at_symmetric m p).eq, Matrix.mul_assoc]

/-- The data a local horizon needs from the metric: at `p`, an equilibrium null congruence for
every null frame direction `û`, with tangent `E û`. For a general metric this is a NAMED
HYPOTHESIS (its existence is not proved here); `ConformalCongruence.congruence` constructs it for
`e^{2x⁰} η`. -/
def EquilibriumCongruences (m : Metric d) (p : Vec d) (F : PointFrame m p) : Type :=
  ∀ u : Vec d, IsNull u → ChartEquilibrium m p (F.E *ᵥ u)

/-- The area change of the pencil of `û`, read from its congruence: `δA(û) = −c · dθ/dλ (p)`, the
pencil weight `c = ∫ (−λ) dλ dA` times minus the focusing rate; `0` off the null cone. -/
def congruenceDeltaA {F : PointFrame m p} (gen : EquilibriumCongruences m p F) (c : ℝ)
    (u : Vec d) : ℝ := by
  classical
  exact if hu : IsNull u then -c * ev p (along (gen u hu).k (expansion m (gen u hu).k)) else 0

/-- **THEOREM** (`deltaA_from_congruence`, general). The area change read from the congruence of a
null frame direction `û` is `c û·R̂ û`, with `R̂` the frame Ricci tensor of the metric. -/
theorem deltaA_from_congruence {F : PointFrame m p} (gen : EquilibriumCongruences m p F)
    (c : ℝ) (u : Vec d) (hu : IsNull u) :
    congruenceDeltaA gen c u = c * (u ⬝ᵥ (F.ricci *ᵥ u)) := by
  simp only [congruenceDeltaA, hu, dite_true, raychaudhuri_focusing_chart, PointFrame.ricci,
    ← quad_frame]
  ring

/-- **THEOREM** (the order of the construction). For the pencil `λ ∈ [−L, 0]` of unit cross
section, the integral of the first-order expansion `θ(p) + λ dθ/dλ(p)` is the area change read
from the congruence with weight `c = L²/2 = ∫₋L⁰ (−λ) dλ`. `θ(p) = 0` is proved, not assumed. -/
theorem integrated_area_chart {F : PointFrame m p} (gen : EquilibriumCongruences m p F)
    (u : Vec d) (hu : IsNull u) (L : ℝ) :
    (∫ t in (-L)..0, ev p (expansion m (gen u hu).k) +
      t * ev p (along (gen u hu).k (expansion m (gen u hu).k))) =
      congruenceDeltaA gen (L ^ 2 / 2) u ∧
    (∫ t in (-L)..0, -t) = L ^ 2 / 2 := by
  refine ⟨?_, ?_⟩
  · simp only [expansion_zero_chart, zero_add, congruenceDeltaA,
      intervalIntegral.integral_mul_const, integral_id, hu, dite_true]
    ring
  · rw [intervalIntegral.integral_neg, integral_id]
    ring

/-- **CONSTRUCTION** (a local horizon from the metric's light rays). At `p`, with an orthonormal
frame and equilibrium congruences: `R` is the frame Ricci tensor, `δA` is read from the
congruences (`congruenceDeltaA`), and the field `raychaudhuri_area` is the theorem
`deltaA_from_congruence`. The matter side (`T`, `δQ = κ c k·T k`, `T_U`) is supplied, as in every
`HorizonGeometry`. -/
def congruenceHorizon {F : PointFrame m p} (gen : EquilibriumCongruences m p F)
    (T : Matrix (Fin d) (Fin d) ℝ) (T_symm : T.IsSymm) (η ħ κ c : ℝ) (η_pos : 0 < η)
    (ħ_pos : 0 < ħ) (κ_pos : 0 < κ) (c_pos : 0 < c) : HorizonGeometry d where
  T := T
  R := F.ricci
  T_symm := T_symm
  R_symm := F.ricci_symm
  η := η
  η_pos := η_pos
  ħ := ħ
  ħ_pos := ħ_pos
  κ := κ
  κ_pos := κ_pos
  c := c
  c_pos := c_pos
  deltaQ k := (κ * c) * (k ⬝ᵥ (T *ᵥ k))
  deltaA := congruenceDeltaA gen c
  TU := ħ * κ / (2 * Real.pi)
  heat_flux _ _ := rfl
  unruh_temp := rfl
  raychaudhuri_area := deltaA_from_congruence gen c

theorem congruenceHorizon_deltaA {F : PointFrame m p} (gen : EquilibriumCongruences m p F)
    (T : Matrix (Fin d) (Fin d) ℝ) (T_symm : T.IsSymm) (η ħ κ c : ℝ) (η_pos : 0 < η)
    (ħ_pos : 0 < ħ) (κ_pos : 0 < κ) (c_pos : 0 < c) (u : Vec d) (hu : IsNull u) :
    (congruenceHorizon gen T T_symm η ħ κ c η_pos ħ_pos κ_pos c_pos).deltaA u =
      -c * ev p (along (gen u hu).k (expansion m (gen u hu).k)) := by
  simp [congruenceHorizon, congruenceDeltaA, hu]

/-! ## A region whose horizons are read from light rays -/

variable {M : Type*}

/-- **CONSTRUCTION** (general). A region of admissible fields `G` whose `R` at each point `x` is the
frame Ricci tensor of a metric chart `chart x` at `pt x`, with equilibrium congruences there (the
NAMED HYPOTHESIS `EquilibriumCongruences`, supplied as `gen`): the `FieldHorizonField` whose
horizon at `x` is `congruenceHorizon (gen x)`. Its area change is read from the light rays at every
point; nothing about `δA` is assumed. -/
def congruenceField (G : FieldDiffGeom M d) (chart : M → Metric d) (pt : M → Vec d)
    (F : ∀ x, PointFrame (chart x) (pt x)) (gen : ∀ x, EquilibriumCongruences (chart x) (pt x) (F x))
    (hR : ∀ x, (F x).ricci = G.R x) (T_symm : ∀ x, (G.T x).IsSymm) (η ħ κ c : ℝ) (η_pos : 0 < η)
    (ħ_pos : 0 < ħ) (κ_pos : 0 < κ) (c_pos : 0 < c) : FieldHorizonField M d where
  toFieldDiffGeom := G
  η := η
  η_pos := η_pos
  ħ := ħ
  ħ_pos := ħ_pos
  c := c
  c_pos := c_pos
  horizon x := congruenceHorizon (gen x) (G.T x) (T_symm x) η ħ κ c η_pos ħ_pos κ_pos c_pos
  horizon_T _ := rfl
  horizon_R x := hR x
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

/-- **THEOREM** (Jacobson with the area change from light rays, general). For the region of
`congruenceField`, `d ≥ 3`: the Clausius relation `δQ = T_U η δA` on every null generator at every
point, with `δA = −c dθ/dλ` along the metric's equilibrium congruences, holds exactly when Einstein's
equation holds with some `Λ` and coupling `2π/(ħη)`. -/
theorem congruence_clausius_iff_einstein (hd : 3 ≤ d) (G : FieldDiffGeom M d)
    (chart : M → Metric d) (pt : M → Vec d) (F : ∀ x, PointFrame (chart x) (pt x))
    (gen : ∀ x, EquilibriumCongruences (chart x) (pt x) (F x)) (hR : ∀ x, (F x).ricci = G.R x)
    (T_symm : ∀ x, (G.T x).IsSymm) (η ħ κ c : ℝ) (η_pos : 0 < η) (ħ_pos : 0 < ħ) (κ_pos : 0 < κ)
    (c_pos : 0 < c) :
    (∀ x k (hk : IsNull k), (κ * c) * (k ⬝ᵥ (G.T x *ᵥ k)) = ħ * κ / (2 * Real.pi) * η *
        (-c * ev (pt x) (along (gen x k hk).k (expansion (chart x) (gen x k hk).k)))) ↔
      ∃ Λ : ℝ, ∀ x, G.R x - ((1 / 2 : ℝ) * minkowskiTrace (G.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant ħ η • G.T x := by
  have h := field_clausius_iff_einstein hd
    (congruenceField G chart pt F gen hR T_symm η ħ κ c η_pos ħ_pos κ_pos c_pos)
  refine Iff.trans ?_ h
  have hA : ∀ x k (hk : IsNull k), congruenceDeltaA (gen x) c k =
      -c * ev (pt x) (along (gen x k hk).k (expansion (chart x) (gen x k hk).k)) := by
    intro x k hk; simp [congruenceDeltaA, hk]
  constructor
  · intro H x k hk
    change (κ * c) * (k ⬝ᵥ (G.T x *ᵥ k)) = ħ * κ / (2 * Real.pi) * η * congruenceDeltaA (gen x) c k
    rw [hA x k hk]; exact H x k hk
  · intro H x k hk
    have := H x k hk
    change (κ * c) * (k ⬝ᵥ (G.T x *ᵥ k)) = ħ * κ / (2 * Real.pi) * η *
      congruenceDeltaA (gen x) c k at this
    rw [hA x k hk] at this; exact this

end

end Unification.Geometry

#print axioms Unification.Geometry.term_chart
#print axioms Unification.Geometry.expansion_transport_chart
#print axioms Unification.Geometry.metric_deformation_eq
#print axioms Unification.Geometry.metricForm
#print axioms Unification.Geometry.deformation_perpendicular_chart
#print axioms Unification.Geometry.deformation_tangent_chart
#print axioms Unification.Geometry.optical_cube_zero_chart
#print axioms Unification.Geometry.expansion_zero_chart
#print axioms Unification.Geometry.raychaudhuri_focusing_chart
#print axioms Unification.Geometry.Equilibrium.toChart
#print axioms Unification.Geometry.PointFrame.ricci
#print axioms Unification.Geometry.quad_frame
#print axioms Unification.Geometry.PointFrame.metricForm_frame
#print axioms Unification.Geometry.PointFrame.ricci_symm
#print axioms Unification.Geometry.EquilibriumCongruences
#print axioms Unification.Geometry.congruenceDeltaA
#print axioms Unification.Geometry.deltaA_from_congruence
#print axioms Unification.Geometry.integrated_area_chart
#print axioms Unification.Geometry.congruenceHorizon
#print axioms Unification.Geometry.congruenceHorizon_deltaA
#print axioms Unification.Geometry.congruenceField
#print axioms Unification.Geometry.congruence_clausius_iff_einstein
