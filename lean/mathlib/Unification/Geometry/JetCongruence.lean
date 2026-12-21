import Unification.Geometry.FrameRegion
import Unification.Geometry.ConformalCongruence

/-!
# Focusing for every metric: congruences that are null and geodesic to first order

`Geometry.raychaudhuri_focusing_chart` takes a `ChartEquilibrium`: a congruence that is exactly
null and affinely geodesic on a neighbourhood of `p`. Its proof uses only the following at `p`:
`g(k,k)` and its first derivatives vanish, the acceleration and its first derivatives vanish, and
the optical map vanishes on the screen. `JetEquilibrium` asks exactly that. For it the same
focusing theorem holds (`raychaudhuri_focusing_jet`), and it exists for **every** metric, at every
point and every nonzero null direction (`jetCongruence`): a vector field quadratic in the chart
coordinates, with the linear part cancelling the Christoffel symbols at `p` and the quadratic part
chosen so that the acceleration vanishes to first order.

**THEOREMS.**
* `ChartEquilibrium.toJet`: an exact equilibrium congruence is a first-order one.
* `raychaudhuri_focusing_jet`, `expansion_zero_jet`: `θ(p) = 0` and `dθ/dλ (p) = −R_{ab} u^a u^b`.
* `focusing_independent`: any two first-order equilibrium congruences at `(p, u)`, exact or not,
  have the same `dθ/dλ (p)`. The focusing rate is fixed by the metric at `p`; an exact light-ray
  congruence, wherever one exists, gives the same value as the constructed one.
* `jetCongruence`: for every `Geometry.Metric`, every `p`, every `u ≠ 0` with `g(p)(u,u) = 0`, a
  `JetEquilibrium`. Its optical map vanishes at `p` (`jetCongruence_deformation`).
* `jetCongruences`: at every point with an orthonormal frame, one for every null frame direction.
* `jetHorizon`, `jetField`, `jet_clausius_iff_einstein`: the local horizon with
  `δA = −c dθ/dλ (p)` read from first-order congruences, and Clausius ⇔ Einstein over any region
  whose `R` is the frame Ricci tensor.
* `frame_clausius_iff_einstein`: **for every metric on `ℝᵈ` with an orthonormal frame field** and
  every smooth conserved frame `T̂`, Clausius with `δA` read from the metric's first-order
  equilibrium congruences at every point and null direction ⇔ Einstein's equation for the
  metric's own Ricci tensor, with some `Λ`.

**NOT SHOWN.** That the constructed field is exactly null and geodesic near `p`: it is so to first
order only. An exact equilibrium congruence for an arbitrary metric needs a local solution of the
eikonal equation `g^{ab} ∂_a S ∂_b S = 0` with prescribed second derivatives at `p` (the geodesic
flow, smooth in its initial data), which is not formalised in the repository. For a general metric the exact version stays the NAMED HYPOTHESIS
`EquilibriumCongruences`; for conformally flat metrics it is constructed
(`Geometry/ConformallyFlat.lean`).
-/

namespace Unification.Geometry

open Matrix Jacobson
open Unification.Geometry.ConformalFRW (δ ev_C)
open Unification.Geometry.ConformalCongruence (coord ev_coord D_coord sum_mul_δ_left
  sum_mul_δ_right)
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-! ## First-order equilibrium congruences and their focusing -/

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

variable {m : Metric d} {p : Vec d}

/-- **CONSTRUCTION**. An exact equilibrium congruence is a first-order one. -/
def ChartEquilibrium.toJet {u : Vec d} (q : ChartEquilibrium m p u) : JetEquilibrium m p u where
  k := q.k
  tangent := q.tangent
  nonzero := q.nonzero
  null_at := q.null_near.self_of_nhds
  null_first i := partial_zero_of_germ q.null_near i
  geodesic_at a := (q.geodesic a).self_of_nhds
  geodesic_first i a := partial_zero_of_germ (q.geodesic a) i
  screen_zero := q.screen_zero

/-- **THEOREM**. `g(p)(u, B v) = 0` for every `v`. -/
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

/-- **THEOREM**. The optical map is nilpotent: `B³ = 0`. -/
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

/-- **THEOREM**. `θ(p) = 0`. -/
theorem expansion_zero_jet {u : Vec d} (q : JetEquilibrium m p u) :
    ev p (expansion m q.k) = 0 := by
  have h := (Matrix.isNilpotent_trace_of_isNilpotent ⟨3, optical_cube_zero_jet q⟩).eq_zero
  simpa [expansion, Matrix.trace, Matrix.diag, atPoint] using h

/-- **THEOREM** (Raychaudhuri focusing for first-order congruences, any metric, any chart).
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

/-- **THEOREM** (the focusing rate is fixed by the metric). Any two first-order equilibrium
congruences at `(p, u)` have the same `dθ/dλ (p)`. -/
theorem focusing_independent {u : Vec d} (q q' : JetEquilibrium m p u) :
    ev p (along q.k (expansion m q.k)) = ev p (along q'.k (expansion m q'.k)) := by
  rw [raychaudhuri_focusing_jet, raychaudhuri_focusing_jet]

/-- **THEOREM**. An exact equilibrium congruence and a first-order one at `(p, u)` focus at the same
rate. -/
theorem focusing_exact_eq_jet {u : Vec d} (q : ChartEquilibrium m p u) (q' : JetEquilibrium m p u) :
    ev p (along q.k (expansion m q.k)) = ev p (along q'.k (expansion m q'.k)) :=
  focusing_independent q.toJet q'

/-! ## Construction for every metric -/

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

/-- **THEOREM**. The optical map of the constructed field vanishes at `p`. -/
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

/-- **CONSTRUCTION** (a first-order equilibrium congruence for every metric). At every point `p` of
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

/-! ## Local horizons from first-order congruences -/

/-- At `p` with a frame: a first-order equilibrium congruence for every null frame direction. -/
def JetCongruences (m : Metric d) (p : Vec d) (F : PointFrame m p) : Type :=
  ∀ u : Vec d, IsNull u → JetEquilibrium m p (F.E *ᵥ u)

/-- **CONSTRUCTION**. Exact congruences give first-order ones. -/
def EquilibriumCongruences.toJet {F : PointFrame m p} (gen : EquilibriumCongruences m p F) :
    JetCongruences m p F := fun u hu => (gen u hu).toJet

theorem PointFrame.mulVec_ne_zero (F : PointFrame m p) {u : Vec d} (hu : u ≠ 0) :
    F.E *ᵥ u ≠ 0 := by
  intro h
  apply hu
  have h1 : (minkowskiMatrix d) *ᵥ u = 0 := by
    rw [← F.orthonormal, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have h2 := congrArg (fun w => minkowskiMatrix d *ᵥ w) h1
  simpa [Matrix.mulVec_mulVec, minkowskiMatrix_mul_self] using h2

/-- **CONSTRUCTION** (first-order congruences at every point with a frame, any metric). -/
def jetCongruences (F : PointFrame m p) : JetCongruences m p F := fun u hu =>
  jetCongruence m p (F.E *ᵥ u) (by rw [F.metricForm_frame]; exact hu.1) (F.mulVec_ne_zero hu.2)

/-- `δA(û) = −c dθ/dλ (p)` along the first-order congruence of `û`; `0` off the null cone. -/
def jetDeltaA {F : PointFrame m p} (gen : JetCongruences m p F) (c : ℝ) (u : Vec d) : ℝ := by
  classical
  exact if hu : IsNull u then -c * ev p (along (gen u hu).k (expansion m (gen u hu).k)) else 0

/-- **THEOREM**. `δA(û) = c û·R̂ û` on every null frame direction. -/
theorem jetDeltaA_eq {F : PointFrame m p} (gen : JetCongruences m p F) (c : ℝ) (u : Vec d)
    (hu : IsNull u) : jetDeltaA gen c u = c * (u ⬝ᵥ (F.ricci *ᵥ u)) := by
  simp only [jetDeltaA, hu, dite_true, raychaudhuri_focusing_jet, PointFrame.ricci, ← quad_frame]
  ring

/-- **THEOREM**. For exact congruences the two readings of `δA` agree. -/
theorem jetDeltaA_toJet {F : PointFrame m p} (gen : EquilibriumCongruences m p F) (c : ℝ) :
    jetDeltaA gen.toJet c = congruenceDeltaA gen c := by
  funext u
  by_cases hu : IsNull u
  · rw [jetDeltaA_eq _ _ _ hu, deltaA_from_congruence _ _ _ hu]
  · simp [jetDeltaA, congruenceDeltaA, hu]

/-- **CONSTRUCTION**. The local horizon at `p` with `δA` read from first-order congruences. -/
def jetHorizon {F : PointFrame m p} (gen : JetCongruences m p F)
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
  deltaA := jetDeltaA gen c
  TU := ħ * κ / (2 * Real.pi)
  heat_flux _ _ := rfl
  unruh_temp := rfl
  raychaudhuri_area := jetDeltaA_eq gen c

variable {M : Type*}

/-- **CONSTRUCTION**. A region of admissible fields whose `R` at each point is the frame Ricci
tensor of a metric chart, with the horizon at each point read from first-order congruences. -/
def jetField' (G : FieldDiffGeom M d) (chart : M → Metric d) (pt : M → Vec d)
    (F : ∀ x, PointFrame (chart x) (pt x)) (gen : ∀ x, JetCongruences (chart x) (pt x) (F x))
    (hR : ∀ x, (F x).ricci = G.R x) (T_symm : ∀ x, (G.T x).IsSymm) (η ħ κ c : ℝ) (η_pos : 0 < η)
    (ħ_pos : 0 < ħ) (κ_pos : 0 < κ) (c_pos : 0 < c) : FieldHorizonField M d where
  toFieldDiffGeom := G
  η := η
  η_pos := η_pos
  ħ := ħ
  ħ_pos := ħ_pos
  c := c
  c_pos := c_pos
  horizon x := jetHorizon (gen x) (G.T x) (T_symm x) η ħ κ c η_pos ħ_pos κ_pos c_pos
  horizon_T _ := rfl
  horizon_R x := hR x
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

/-- **THEOREM** (Jacobson with `δA` from first-order congruences). Over `jetField'`, `d ≥ 3`:
Clausius on every null generator at every point, with `δA = −c dθ/dλ` along the congruences,
holds exactly when Einstein's equation holds with some `Λ`. -/
theorem jet_clausius_iff_einstein (hd : 3 ≤ d) (G : FieldDiffGeom M d)
    (chart : M → Metric d) (pt : M → Vec d) (F : ∀ x, PointFrame (chart x) (pt x))
    (gen : ∀ x, JetCongruences (chart x) (pt x) (F x)) (hR : ∀ x, (F x).ricci = G.R x)
    (T_symm : ∀ x, (G.T x).IsSymm) (η ħ κ c : ℝ) (η_pos : 0 < η) (ħ_pos : 0 < ħ) (κ_pos : 0 < κ)
    (c_pos : 0 < c) :
    (∀ x k (hk : IsNull k), (κ * c) * (k ⬝ᵥ (G.T x *ᵥ k)) = ħ * κ / (2 * Real.pi) * η *
        (-c * ev (pt x) (along (gen x k hk).k (expansion (chart x) (gen x k hk).k)))) ↔
      ∃ Λ : ℝ, ∀ x, G.R x - ((1 / 2 : ℝ) * minkowskiTrace (G.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant ħ η • G.T x := by
  have h := field_clausius_iff_einstein hd
    (jetField' G chart pt F gen hR T_symm η ħ κ c η_pos ħ_pos κ_pos c_pos)
  refine Iff.trans ?_ h
  have hA : ∀ x k (hk : IsNull k), jetDeltaA (gen x) c k =
      -c * ev (pt x) (along (gen x k hk).k (expansion (chart x) (gen x k hk).k)) := by
    intro x k hk; simp [jetDeltaA, hk]
  constructor
  · intro H x k hk
    change (κ * c) * (k ⬝ᵥ (G.T x *ᵥ k)) = ħ * κ / (2 * Real.pi) * η * jetDeltaA (gen x) c k
    rw [hA x k hk]; exact H x k hk
  · intro H x k hk
    have := H x k hk
    change (κ * c) * (k ⬝ᵥ (G.T x *ᵥ k)) = ħ * κ / (2 * Real.pi) * η * jetDeltaA (gen x) c k at this
    rw [hA x k hk] at this; exact this

/-! ## Every metric with a frame field -/

open FrameRegion

/-- **THEOREM** (Clausius from first-order equilibrium congruences ⇔ Einstein, **every metric with a
frame field**). The `δA` used equals the light-ray `δA` wherever an exact congruence exists
(`focusing_exact_eq_jet`).
Let `m` be any metric on `ℝᵈ`, `d ≥ 3`, with an orthonormal frame field `E`, and `T̂` any smooth
conserved symmetric frame tensor. For any choice `gen` of first-order equilibrium congruences at
every point (one exists: `jetCongruences`), Clausius `δQ = T_U η δA` on every null frame direction `k`
at every point (generator `E k`), with `δA = −c dθ/dλ` along the congruence of `k`, holds exactly when
`R̂ − ½ (tr R̂) η + Λ η = (2π/ħη) T̂` for some `Λ`, with `R̂ = Eᵀ Ric(g) E` the metric's own Ricci
tensor in the frame. -/
theorem frame_clausius_iff_einstein (hd : 3 ≤ d) [NeZero d] (m : Metric d) (F : FrameField m)
    (gen : ∀ x, JetCongruences m x (F.at x))
    (T : Vec d → Matrix (Fin d) (Fin d) ℝ) (hT : T ∈ ConformalFRW.smoothTensors d)
    (hdivT : divF F ⟨T, hT⟩ = 0) (T_symm : ∀ x, (T x).IsSymm)
    (η ħ κ c : ℝ) (η_pos : 0 < η) (ħ_pos : 0 < ħ) (κ_pos : 0 < κ) (c_pos : 0 < c) :
    (∀ x k (hk : IsNull k), (κ * c) * (k ⬝ᵥ (T x *ᵥ k)) = ħ * κ / (2 * Real.pi) * η *
        (-c * ev x (along (gen x k hk).k (expansion m (gen x k hk).k)))) ↔
      ∃ Λ : ℝ, ∀ x, Rhat F x - ((1 / 2 : ℝ) * minkowskiTrace (Rhat F x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant ħ η • T x :=
  jet_clausius_iff_einstein hd (geom F T hT hdivT) (fun _ => m) (fun x => x) F.at gen
    (fun x => at_ricci F x) T_symm η ħ κ c η_pos ħ_pos κ_pos c_pos

/-- **THEOREM** (the same with the constructed congruences). -/
theorem frame_clausius_iff_einstein' (hd : 3 ≤ d) [NeZero d] (m : Metric d) (F : FrameField m)
    (T : Vec d → Matrix (Fin d) (Fin d) ℝ) (hT : T ∈ ConformalFRW.smoothTensors d)
    (hdivT : divF F ⟨T, hT⟩ = 0) (T_symm : ∀ x, (T x).IsSymm)
    (η ħ κ c : ℝ) (η_pos : 0 < η) (ħ_pos : 0 < ħ) (κ_pos : 0 < κ) (c_pos : 0 < c) :
    (∀ x k (hk : IsNull k), (κ * c) * (k ⬝ᵥ (T x *ᵥ k)) = ħ * κ / (2 * Real.pi) * η *
        (-c * ev x (along (jetCongruences (F.at x) k hk).k
          (expansion m (jetCongruences (F.at x) k hk).k)))) ↔
      ∃ Λ : ℝ, ∀ x, Rhat F x - ((1 / 2 : ℝ) * minkowskiTrace (Rhat F x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant ħ η • T x :=
  frame_clausius_iff_einstein hd m F (fun x => jetCongruences (F.at x)) T hT hdivT T_symm η ħ κ c
    η_pos ħ_pos κ_pos c_pos

end

end Unification.Geometry

#print axioms Unification.Geometry.JetEquilibrium
#print axioms Unification.Geometry.ChartEquilibrium.toJet
#print axioms Unification.Geometry.deformation_perpendicular_jet
#print axioms Unification.Geometry.deformation_tangent_jet
#print axioms Unification.Geometry.optical_cube_zero_jet
#print axioms Unification.Geometry.expansion_zero_jet
#print axioms Unification.Geometry.raychaudhuri_focusing_jet
#print axioms Unification.Geometry.focusing_independent
#print axioms Unification.Geometry.focusing_exact_eq_jet
#print axioms Unification.Geometry.yc
#print axioms Unification.Geometry.ev_yc_self
#print axioms Unification.Geometry.D_yc
#print axioms Unification.Geometry.Γp
#print axioms Unification.Geometry.dΓp
#print axioms Unification.Geometry.Alin
#print axioms Unification.Geometry.Wc
#print axioms Unification.Geometry.Vc
#print axioms Unification.Geometry.wv
#print axioms Unification.Geometry.Qc
#print axioms Unification.Geometry.Qc_symm
#print axioms Unification.Geometry.sum_u_wv
#print axioms Unification.Geometry.Qc_contract
#print axioms Unification.Geometry.jetField
#print axioms Unification.Geometry.ev_jetField
#print axioms Unification.Geometry.D_jetField
#print axioms Unification.Geometry.ev_D_jetField
#print axioms Unification.Geometry.ev_DD_jetField
#print axioms Unification.Geometry.jetCongruence_deformation
#print axioms Unification.Geometry.ev_D_deformation
#print axioms Unification.Geometry.jet_geodesic_at
#print axioms Unification.Geometry.jet_geodesic_first
#print axioms Unification.Geometry.jet_null_first
#print axioms Unification.Geometry.jet_null_at
#print axioms Unification.Geometry.jetCongruence
#print axioms Unification.Geometry.JetCongruences
#print axioms Unification.Geometry.EquilibriumCongruences.toJet
#print axioms Unification.Geometry.PointFrame.mulVec_ne_zero
#print axioms Unification.Geometry.jetCongruences
#print axioms Unification.Geometry.jetDeltaA
#print axioms Unification.Geometry.jetDeltaA_eq
#print axioms Unification.Geometry.jetDeltaA_toJet
#print axioms Unification.Geometry.jetHorizon
#print axioms Unification.Geometry.jetField'
#print axioms Unification.Geometry.jet_clausius_iff_einstein
#print axioms Unification.Geometry.frame_clausius_iff_einstein
#print axioms Unification.Geometry.frame_clausius_iff_einstein'
