import DimensionalUnification.Hangs.Geometry
import DimensionalUnification.Core.Horizon

/-!
# Light rays are focused by curvature

`S6.HorizonGeometry.raychaudhuri_area` takes as given that the area of a small bundle of light rays changes by
`c R_{ab} k^a k^b`. Here it is a theorem about the metric's own Ricci tensor, at every point and in every null direction.

1. `expansion_transport_chart`: for any smooth velocity field, the acceleration, the expansion `θ` and the curvature are
   related by one identity that holds on the whole chart.
2. `JetEquilibrium`: a bundle of rays through `p` that is null and unaccelerated to first order at `p`, with no expansion,
   shear or twist there. The next proof uses exactly this.
3. `raychaudhuri_focusing_jet`: along such a bundle `dθ/dλ = -R_{ab} u^a u^b` at `p`.
4. `jetCongruence`: such a bundle exists for **every** smooth metric, point and null direction.

**Limit.** The bundle that `jetCongruence` builds is null and unaccelerated at `p` to first order, not exactly along the rays.
The focusing rate at `p` depends only on the metric (step 3), so an exact bundle would give the same number.

Taken from `todd866/nine-fourths` (`Unification/Geometry/ChartFocusing.lean`, `JetCongruence.lean`).
-/

namespace DimensionalUnification.Geometry

open Matrix DimensionalUnification.S6
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-! ## Velocity fields -/

abbrev Velocity (d : ℕ) := Fin d → Scalar d

def value (p : Vec d) (k : Velocity d) : Vec d := fun a => ev p (k a)

/-- Covariant velocity gradient, with vector index first. -/
def deformation (m : Metric d) (k : Velocity d) : Tensor d :=
  fun a i => D i (k a) + ∑ b, gamma m a i b * k b

def acceleration (m : Metric d) (k : Velocity d) (a : Fin d) : Scalar d :=
  ∑ i, k i * deformation m k a i

def expansion (m : Metric d) (k : Velocity d) : Scalar d := (deformation m k).trace

def along (k : Velocity d) (f : Scalar d) : Scalar d := ∑ i, k i * D i f

def atPoint (p : Vec d) (A : Tensor d) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => ev p (A a b)

/-- Metric square of the tangent field in the varying chart metric. -/
def tangentSquare (m : Metric d) (k : Velocity d) : Scalar d :=
  ∑ a, ∑ b, m.g a b * k a * k b

/-! ## The transport identity -/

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

/-- (the transport identity in any chart). For any smooth velocity field `k`,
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

/-- `2 g_{ab} k^a B^b_i = ∂_i (g_{ab} k^a k^b)` on the whole chart: the image of the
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

/-! ## Frames -/

/-- The metric's bilinear form at `p` in the chart: `g_{ab}(p) u^a v^b`. -/
def metricForm (m : Metric d) (p : Vec d) (u v : Vec d) : ℝ := u ⬝ᵥ (atPoint p m.g *ᵥ v)

/-- An orthonormal frame at `p`: the columns of `E` are coordinate components of frame vectors,
and `Eᵀ g(p) E = η`. A frame vector with components `û` has coordinate components `E û`. -/
structure PointFrame (m : Metric d) (p : Vec d) where
  E : Matrix (Fin d) (Fin d) ℝ
  orthonormal : Eᵀ * atPoint p m.g * E = minkowskiMatrix d

variable {m : Metric d} {p : Vec d}

/-- Components in the frame of a tensor given in the chart: `Eᵀ A(p) E`. -/
def PointFrame.components (F : PointFrame m p) (A : Tensor d) : Matrix (Fin d) (Fin d) ℝ :=
  F.Eᵀ * atPoint p A * F.E

theorem quad_frame (E M : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) :
    (E *ᵥ v) ⬝ᵥ (M *ᵥ (E *ᵥ v)) = v ⬝ᵥ ((Eᵀ * M * E) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm]

/-- The metric's form on frame vectors is the Minkowski form: `E û` is null for `g(p)`
exactly when `û` is null for `η`. -/
theorem PointFrame.metricForm_frame (F : PointFrame m p) (v : Vec d) :
    metricForm m p (F.E *ᵥ v) (F.E *ᵥ v) = minkowskiForm v v := by
  unfold metricForm minkowskiForm
  rw [quad_frame, F.orthonormal]

theorem PointFrame.components_symm (F : PointFrame m p) {A : Tensor d} (hA : A.IsSymm) :
    (F.components A).IsSymm := by
  have h : (atPoint p A).IsSymm :=
    Matrix.ext fun i j => congrArg (ev p) (congrFun (congrFun hA.eq i) j)
  unfold PointFrame.components
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    h.eq, Matrix.mul_assoc]

theorem minkowskiMatrix_mul_self (d : ℕ) : minkowskiMatrix d * minkowskiMatrix d = 1 := by
  unfold minkowskiMatrix
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  split_ifs <;> norm_num

theorem PointFrame.mulVec_ne_zero (F : PointFrame m p) {u : Vec d} (hu : u ≠ 0) :
    F.E *ᵥ u ≠ 0 := by
  intro h
  apply hu
  have h1 : (minkowskiMatrix d) *ᵥ u = 0 := by
    rw [← F.orthonormal, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have h2 := congrArg (fun w => minkowskiMatrix d *ᵥ w) h1
  simpa [Matrix.mulVec_mulVec, minkowskiMatrix_mul_self] using h2

/-! ## Focusing -/

/-- **First-order equilibrium null congruence** at `p` with tangent `u`. A smooth velocity field
whose norm `g(k,k)` and acceleration `k^i ∇_i k^a` vanish at `p` with their first derivatives, and
whose optical map vanishes on the screen `u^⊥/⟨u⟩` at `p`. These are the conditions that the proof of
focusing at `p` uses. -/
structure JetEquilibrium (m : Metric d) (p : Vec d) (u : Vec d) where
  k : Velocity d
  tangent : value p k = u
  nonzero : u ≠ 0
  null_at : ev p (tangentSquare m k) = 0
  null_first : ∀ i, ev p (D i (tangentSquare m k)) = 0
  geodesic_at : ∀ a, ev p (acceleration m k a) = 0
  geodesic_first : ∀ i a, ev p (D i (acceleration m k a)) = 0
  screen_zero : ∀ v, metricForm m p u v = 0 → ∃ t : ℝ, atPoint p (deformation m k) *ᵥ v = t • u

/-- `g(p)(u, B v) = 0` for every `v`. -/
theorem deformation_perpendicular_jet {u : Vec d} (q : JetEquilibrium m p u) (v : Vec d) :
    metricForm m p u (atPoint p (deformation m q.k) *ᵥ v) = 0 := by
  have col (i : Fin d) : ∑ a, ∑ b, ev p (m.g a b) * ev p (q.k a) *
      ev p (deformation m q.k b i) = 0 := by
    have h := congrArg (ev p) (metric_deformation_eq m q.k i)
    rw [q.null_first i] at h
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

theorem deformation_tangent_jet {u : Vec d} (q : JetEquilibrium m p u) :
    atPoint p (deformation m q.k) *ᵥ u = 0 := by
  suffices hv : atPoint p (deformation m q.k) *ᵥ value p q.k = 0 by rwa [q.tangent] at hv
  funext a
  have h := q.geodesic_at a
  simpa [acceleration, atPoint, value, Matrix.mulVec, dotProduct, mul_comm] using h

/-- The optical map is nilpotent: `B³ = 0`. -/
theorem optical_cube_zero_jet {u : Vec d} (q : JetEquilibrium m p u) :
    (atPoint p (deformation m q.k)) ^ 3 = 0 := by
  let Bp := atPoint p (deformation m q.k)
  have hBu : Bp *ᵥ u = 0 := deformation_tangent_jet q
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨t, ht⟩ := q.screen_zero (Bp *ᵥ v) (deformation_perpendicular_jet q v)
  change Bp ^ 3 *ᵥ v = (0 : Matrix _ _ ℝ) *ᵥ v
  rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ht,
    Matrix.mulVec_smul, hBu, smul_zero, Matrix.zero_mulVec]

/-- `θ(p) = 0`. -/
theorem expansion_zero_jet {u : Vec d} (q : JetEquilibrium m p u) :
    ev p (expansion m q.k) = 0 := by
  have h := (Matrix.isNilpotent_trace_of_isNilpotent ⟨3, optical_cube_zero_jet q⟩).eq_zero
  simpa [expansion, Matrix.trace, Matrix.diag, atPoint] using h

/-- (Raychaudhuri focusing for first-order congruences, any metric, any chart).
`dθ/dλ (p) = −R_{ab}(p) u^a u^b`. -/
theorem raychaudhuri_focusing_jet {u : Vec d} (q : JetEquilibrium m p u) :
    ev p (along q.k (expansion m q.k)) = -(u ⬝ᵥ (atPoint p (ricci m) *ᵥ u)) := by
  let Bp := atPoint p (deformation m q.k)
  have nil : IsNilpotent (Bp * Bp) := by
    refine ⟨3, ?_⟩
    rw [← pow_two, ← pow_mul, Nat.mul_comm 2 3, pow_mul,
      show Bp ^ 3 = 0 from optical_cube_zero_jet q, zero_pow (by decide : 2 ≠ 0)]
  have ht : (Bp * Bp).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have h := congrArg (ev p) (expansion_transport_chart m q.k)
  have hacc : ∀ b, ev p (acceleration m q.k b) = 0 := q.geodesic_at
  have hdacc : ∀ a, ev p (D a (acceleration m q.k a)) = 0 := fun a => q.geodesic_first a a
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

/-! ## Such a bundle exists for every metric -/

/-- Kronecker delta. -/
def δ (i j : Fin d) : ℝ := if i = j then 1 else 0

@[simp] theorem ev_C (p : Vec d) (r : ℝ) : ev p (C r) = r := rfl

theorem sum_mul_δ_left (f : Fin d → ℝ) (j : Fin d) : ∑ i, f i * δ i j = f j := by
  rw [Finset.sum_eq_single j]
  · simp [δ]
  · intro b _ hb; simp [δ, hb]
  · simp

/-- The coordinate `x^j` as a smooth scalar. -/
def coord (j : Fin d) : Scalar d :=
  ⟨fun x => x j, (show ContDiff ℝ ∞ (fun x : Vec d => x j) from
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff)⟩

theorem ev_coord (j : Fin d) (x : Vec d) : ev x (coord j) = x j := rfl

theorem D_coord (i j : Fin d) : D i (coord j) = C (δ j i) := by
  apply Subtype.ext; funext x
  change fderiv ℝ (fun y : Vec d => y j) x (Pi.single i 1) = δ j i
  have : (fun y : Vec d => y j) = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j :=
    rfl
  rw [this, ContinuousLinearMap.fderiv]
  simp [Pi.single_apply, δ]

section Construction

variable (m p)

/-- `y^i = x^i − p^i`. -/
def yc (i : Fin d) : Scalar d := coord i - C (p i)

theorem ev_yc_self (i : Fin d) : ev p (yc p i) = 0 := by simp [yc, ev_coord]

theorem D_yc (j i : Fin d) : D j (yc p i) = C (δ i j) := by simp [yc, D_coord]

/-- Christoffel symbols at `p`. -/
def Γp (a i b : Fin d) : ℝ := ev p (gamma m a i b)

/-- Their first derivatives at `p`. -/
def dΓp (j a i b : Fin d) : ℝ := ev p (D j (gamma m a i b))

variable (u : Vec d)

/-- The linear part: `A^a_i = −Γ^a_{ib}(p) u^b`. -/
def Alin (a i : Fin d) : ℝ := -∑ b, Γp m p a i b * u b

/-- `W^a_{ji} = ∂_j Γ^a_{ib}(p) u^b + Γ^a_{ib}(p) A^b_j`. -/
def Wc (a j i : Fin d) : ℝ := ∑ b, (dΓp m p j a i b * u b + Γp m p a i b * Alin m p u b j)

/-- `V^a_j = u^i W^a_{ji}`. -/
def Vc (a j : Fin d) : ℝ := ∑ i, u i * Wc m p u a j i

/-- `w = u / |u|²_E`, a covector with `w·u = 1`. -/
def wv (i : Fin d) : ℝ := u i / ∑ l, u l * u l

/-- The quadratic part: `Q^a_{ij} = −(V^a_i w_j + w_i V^a_j) + (V^a·u) w_i w_j`, symmetric in
`i, j`, with `Q^a_{ij} u^i = −V^a_j`. -/
def Qc (a i j : Fin d) : ℝ :=
  -(Vc m p u a i * wv u j + wv u i * Vc m p u a j) + (∑ l, Vc m p u a l * u l) * wv u i * wv u j

theorem Qc_symm (a i j : Fin d) : Qc m p u a i j = Qc m p u a j i := by unfold Qc; ring

theorem sum_u_wv (hu : u ≠ 0) : ∑ i, u i * wv u i = 1 := by
  have hpos : 0 < ∑ l, u l * u l := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    exact lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (f := fun l => u l * u l) (fun l _ => mul_self_nonneg (u l))
        (Finset.mem_univ i))
  simp only [wv, mul_div_assoc', ← Finset.sum_div]
  exact div_self hpos.ne'

theorem Qc_contract (hu : u ≠ 0) (a j : Fin d) :
    ∑ i, u i * Qc m p u a i j = -Vc m p u a j := by
  have h1 := sum_u_wv u hu
  have expand : ∀ i, u i * Qc m p u a i j = -(wv u j * (u i * Vc m p u a i)) -
      Vc m p u a j * (u i * wv u i) + (∑ l, Vc m p u a l * u l) * wv u j * (u i * wv u i) := by
    intro i; unfold Qc; ring
  rw [Finset.sum_congr rfl fun i _ => expand i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  have h2 : ∑ i, u i * Vc m p u a i = ∑ l, Vc m p u a l * u l :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]; ring

/-- **The congruence**: `k^a = u^a + A^a_i y^i + ½ Q^a_{il} y^i y^l`. -/
def jetField : Velocity d := fun a =>
  C (u a) + ∑ i, C (Alin m p u a i) * yc p i +
    ∑ i, ∑ l, C (Qc m p u a i l / 2) * (yc p i * yc p l)

theorem ev_jetField (a : Fin d) : ev p (jetField m p u a) = u a := by
  simp [jetField, map_sum, ev_yc_self]

/-- `∂_j k^a = A^a_j + Q^a_{jl} y^l`. -/
theorem D_jetField (j a : Fin d) :
    D j (jetField m p u a) = C (Alin m p u a j) + ∑ l, C (Qc m p u a j l) * yc p l := by
  apply Subtype.ext; funext x
  change ev x (D j (jetField m p u a)) = ev x (C (Alin m p u a j) + ∑ l, C (Qc m p u a j l) * yc p l)
  simp only [jetField, map_add, map_sum, D_mul, D_const, D_yc, zero_mul, zero_add, map_mul, ev_C]
  rw [sum_mul_δ_left (fun i => Alin m p u a i) j]
  have hq : ∀ i l, Qc m p u a i l / 2 * (δ i j * ev x (yc p l) + ev x (yc p i) * δ l j) =
      Qc m p u a i l / 2 * ev x (yc p l) * δ i j + Qc m p u a i l / 2 * ev x (yc p i) * δ l j := by
    intro i l; ring
  simp only [hq, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i l => Qc m p u a i l / 2 * ev x (yc p l) * δ i j)]
  have h1 : ∀ l, ∑ i, Qc m p u a i l / 2 * ev x (yc p l) * δ i j =
      Qc m p u a j l / 2 * ev x (yc p l) :=
    fun l => sum_mul_δ_left (fun i => Qc m p u a i l / 2 * ev x (yc p l)) j
  have h2 : ∀ i, ∑ l, Qc m p u a i l / 2 * ev x (yc p i) * δ l j =
      Qc m p u a i j / 2 * ev x (yc p i) :=
    fun i => sum_mul_δ_left (fun l => Qc m p u a i l / 2 * ev x (yc p i)) j
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_congr rfl fun i _ => h2 i,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Qc_symm m p u a l j]; ring

theorem ev_D_jetField (j a : Fin d) : ev p (D j (jetField m p u a)) = Alin m p u a j := by
  simp [D_jetField, map_sum, ev_yc_self]

theorem ev_DD_jetField (i j a : Fin d) :
    ev p (D i (D j (jetField m p u a))) = Qc m p u a j i := by
  rw [D_jetField]
  simp only [map_add, map_sum, D_mul, D_const, D_yc, zero_mul, zero_add, map_mul, ev_C]
  simp [sum_mul_δ_left]

/-- The optical map of the constructed field vanishes at `p`. -/
theorem jetCongruence_deformation (a i : Fin d) :
    ev p (deformation m (jetField m p u) a i) = 0 := by
  simp only [deformation, map_add, map_sum, map_mul, ev_D_jetField, ev_jetField]
  unfold Alin Γp
  ring

theorem ev_D_deformation (j a i : Fin d) :
    ev p (D j (deformation m (jetField m p u) a i)) = Qc m p u a i j + Wc m p u a j i := by
  simp only [deformation, map_add, map_sum, D_mul, map_mul, ev_DD_jetField, ev_D_jetField,
    ev_jetField]
  unfold Wc dΓp Γp
  rfl

theorem jet_geodesic_at (a : Fin d) : ev p (acceleration m (jetField m p u) a) = 0 := by
  simp [acceleration, map_sum, jetCongruence_deformation]

theorem jet_geodesic_first (hu : u ≠ 0) (j a : Fin d) :
    ev p (D j (acceleration m (jetField m p u) a)) = 0 := by
  simp only [acceleration, map_sum, D_mul, map_add, map_mul, jetCongruence_deformation,
    mul_zero, zero_add, ev_jetField, ev_D_deformation]
  have h := Qc_contract m p u hu a j
  have hs : ∀ i, Qc m p u a i j = Qc m p u a j i := fun i => Qc_symm m p u a i j
  simp only [mul_add, Finset.sum_add_distrib]
  unfold Vc at h
  linarith

theorem jet_null_first (i : Fin d) : ev p (D i (tangentSquare m (jetField m p u))) = 0 := by
  have h := congrArg (ev p) (metric_deformation_eq m (jetField m p u) i)
  simp only [map_add, map_sum, map_mul, jetCongruence_deformation, mul_zero,
    Finset.sum_const_zero, add_zero] at h
  exact h.symm

theorem jet_null_at (hu : metricForm m p u u = 0) :
    ev p (tangentSquare m (jetField m p u)) = 0 := by
  rw [← hu]
  simp only [tangentSquare, map_sum, map_mul, ev_jetField, metricForm, dotProduct, Matrix.mulVec,
    atPoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- (a first-order equilibrium congruence for every metric). At every point `p` of
the chart of any `Geometry.Metric`, for every `u ≠ 0` with `g(p)(u,u) = 0`. -/
def jetCongruence (hu : metricForm m p u u = 0) (hne : u ≠ 0) : JetEquilibrium m p u where
  k := jetField m p u
  tangent := funext (ev_jetField m p u)
  nonzero := hne
  null_at := jet_null_at m p u hu
  null_first := jet_null_first m p u
  geodesic_at := jet_geodesic_at m p u
  geodesic_first := jet_geodesic_first m p u hne
  screen_zero v _ := ⟨0, by
    rw [zero_smul]; funext a
    simp [Matrix.mulVec, dotProduct, atPoint, jetCongruence_deformation]⟩

end Construction

end

end DimensionalUnification.Geometry

#print axioms DimensionalUnification.Geometry.expansion_transport_chart
#print axioms DimensionalUnification.Geometry.raychaudhuri_focusing_jet
#print axioms DimensionalUnification.Geometry.jetCongruence
