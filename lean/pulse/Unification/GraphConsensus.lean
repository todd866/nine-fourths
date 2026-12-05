import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Unification.Synchrony

/-!
# Graph consensus

The real graph Laplacian governs the linear coupling equation `x' = −Lx` on a finite graph.

**Reading.** A connected coupling graph supports a shared clock. Each disconnected component
can keep its own time.
-/

namespace Unification.GraphConsensus

open Filter Matrix
open scoped Topology

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "L" => G.lapMatrix ℝ

private theorem dotProduct_lapMatrix (x y : V → ℝ) :
    x ⬝ᵥ (L *ᵥ y) = (L *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose, (G.isSymm_lapMatrix ℝ).eq]

/-- The total of the Laplacian coordinates vanishes, since `L` is symmetric and annihilates `1`. -/
theorem mean_conserved (x : V → ℝ) : (∑ i, (L *ᵥ x) i) = 0 := by
  calc
    (∑ i, (L *ᵥ x) i) = (1 : V → ℝ) ⬝ᵥ (L *ᵥ x) := by simp [dotProduct]
    _ = (L *ᵥ (1 : V → ℝ)) ⬝ᵥ x := dotProduct_lapMatrix G 1 x
    _ = 0 := by simp [SimpleGraph.lapMatrix_mulVec_one_eq_zero]

/-- On a connected graph the equilibrium vectors are exactly the constant vectors. -/
theorem equilibria_iff_constant (hG : G.Connected) (x : V → ℝ) :
    L *ᵥ x = 0 ↔ ∀ i j, x i = x j := by
  rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  exact ⟨fun h i j => h i j (hG i j), fun h i j _ => h i j⟩

/-- Each undirected edge contributes its squared coordinate difference once. The ordered
adjacency sum counts each edge twice. -/
theorem energy_eq_edge_sum (x : V → ℝ) :
    x ⬝ᵥ (L *ᵥ x) = (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂' ℝ G]

/-- The Laplacian quadratic form is nonnegative. -/
theorem energy_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ (L *ᵥ x) := by
  rw [energy_eq_edge_sum]
  positivity

/-- A differentiable trajectory obeys the linear graph coupling equation at every time. -/
def IsSolution (x : ℝ → V → ℝ) : Prop :=
  ∀ t, HasDerivAt x (-(L *ᵥ x t)) t

/-- The total, and therefore the mean on a nonempty graph, is constant along a solution. -/
theorem total_conserved {x : ℝ → V → ℝ} (hx : IsSolution G x) (s t : ℝ) :
    (∑ i, x s i) = ∑ i, x t i := by
  refine Unification.Correspondence.const_of_hasDerivAt_zero (f := fun r => ∑ i, x r i) ?_ s t
  intro r
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDerivAt_pi.mp (hx r) i
  simpa only [Pi.neg_apply, Finset.sum_neg_distrib, mean_conserved, neg_zero] using hd

/-- Along the coupling equation the squared Euclidean norm has derivative `−2 xᵀ L x`,
which is nonpositive. -/
theorem energy_derivative {x : ℝ → V → ℝ} {t : ℝ} (hx : HasDerivAt x (-(L *ᵥ x t)) t) :
    HasDerivAt (fun s => ‖(WithLp.toLp 2 (x s) : EuclideanSpace ℝ V)‖ ^ 2)
      (-2 * (x t ⬝ᵥ (L *ᵥ x t))) t ∧ -2 * (x t ⬝ᵥ (L *ᵥ x t)) ≤ 0 := by
  constructor
  · simp only [EuclideanSpace.real_norm_sq_eq]
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.mp hx i).fun_pow 2
    have hrate : (∑ i, (2 : ℝ) * x t i ^ 1 * (-(L *ᵥ x t)) i) =
        -2 * (x t ⬝ᵥ (L *ᵥ x t)) := by
      simp only [dotProduct, Finset.mul_sum, Pi.neg_apply, pow_one]
      exact Finset.sum_congr rfl fun i _ => by ring
    simpa only [Nat.cast_ofNat, Nat.reduceSub, hrate] using hd
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (energy_nonneg G (x t))

/-- A disconnected, nonempty graph admits a nonconstant equilibrium. The witness is the
indicator of one connected component. -/
theorem disconnected_two_clocks [Nonempty V] (hG : ¬ G.Connected) :
    ∃ x : V → ℝ, L *ᵥ x = 0 ∧ ∃ i j, x i ≠ x j := by
  classical
  have h : ¬ ∀ i j, G.Reachable i j := fun h => hG ⟨h⟩
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  refine ⟨fun k => if G.connectedComponentMk k = G.connectedComponentMk i then 1 else 0, ?_,
    i, j, ?_⟩
  · exact (LinearMap.mem_ker.mp (G.mem_ker_toLin'_lapMatrix_of_connectedComponent
      (G.connectedComponentMk i)))
  · have hji : G.connectedComponentMk j ≠ G.connectedComponentMk i :=
      fun h => hij ((SimpleGraph.ConnectedComponent.eq.mp h).symm)
    simp [hji]

private theorem scalar_decay {c : ℝ} {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (-c * a t) t) (t : ℝ) :
    a t = Real.exp (-c * t) * a 0 := by
  have hprod (s : ℝ) : HasDerivAt (fun r => Real.exp (c * r) * a r) 0 s := by
    convert ((hasDerivAt_const_mul c).exp.mul (ha s)) using 1
    ring
  have h := Unification.Correspondence.const_of_hasDerivAt_zero hprod t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [← h, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- Every solution on a connected finite graph converges to the constant vector whose value
is the arithmetic mean of its initial state. Positive Laplacian modes decay exponentially. -/
theorem tends_to_mean (hG : G.Connected) {x : ℝ → V → ℝ} (hx : IsSolution G x) :
    Tendsto x atTop (𝓝 (fun _ : V => (∑ i, x 0 i) / (Fintype.card V : ℝ))) := by
  classical
  have := hG.nonempty
  let hL := SimpleGraph.posSemidef_lapMatrix ℝ G
  let basis := hL.1.eigenvectorBasis
  let rate := hL.1.eigenvalues
  let mode (j : V) : V → ℝ := ⇑(basis j)
  let coeff (j : V) (t : ℝ) : ℝ := mode j ⬝ᵥ x t
  let limitCoeff (j : V) : ℝ := if rate j = 0 then coeff j 0 else 0
  let limit : V → ℝ := ∑ j, limitCoeff j • mode j
  have hmode (j : V) : L *ᵥ mode j = rate j • mode j := hL.1.mulVec_eigenvectorBasis j
  have hcoeffDeriv (j : V) (t : ℝ) : HasDerivAt (coeff j) (-rate j * coeff j t) t := by
    have hd : HasDerivAt (coeff j) (mode j ⬝ᵥ -(L *ᵥ x t)) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hasDerivAt_pi.mp (hx t) i).const_mul (mode j i)
    rw [dotProduct_neg, dotProduct_lapMatrix, hmode, smul_dotProduct, smul_eq_mul, ← neg_mul] at hd
    exact hd
  have hrep (t : ℝ) : (∑ j, coeff j t • mode j) = x t := by
    have hcoeff (j : V) : basis.repr (WithLp.toLp 2 (x t)) j = coeff j t := by
      rw [basis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_toLp, hcoeff] using
      congrArg WithLp.ofLp (basis.sum_repr (WithLp.toLp 2 (x t)))
  have hcoeffLimit (j : V) : Tendsto (coeff j) atTop (𝓝 (limitCoeff j)) := by
    by_cases hj : rate j = 0
    · have hconst (t : ℝ) : coeff j t = coeff j 0 := by
        simp [scalar_decay (hcoeffDeriv j) t, hj]
      rw [show limitCoeff j = coeff j 0 by simp [limitCoeff, hj]]
      exact tendsto_const_nhds.congr fun t => (hconst t).symm
    · have hpos : 0 < rate j := lt_of_le_of_ne (hL.eigenvalues_nonneg j) (Ne.symm hj)
      have h := (Unification.Synchrony.CoupledPair.exp_neg_tendsto hpos).mul_const (coeff j 0)
      simpa only [limitCoeff, ite_eq_right hj, zero_mul] using
        h.congr (fun t => (scalar_decay (hcoeffDeriv j) t).symm)
  have hlim : Tendsto x atTop (𝓝 limit) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h := tendsto_finsetSum Finset.univ fun j _ => (hcoeffLimit j).mul_const (mode j i)
    have hcoord : limit i = ∑ j, limitCoeff j * mode j i := by
      simp [limit, Finset.sum_apply, Pi.smul_apply]
    rw [hcoord]
    refine h.congr fun t => ?_
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hrep t) i
  have hker : L *ᵥ limit = 0 := by
    dsimp only [limit]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mulVec_smul, hmode]
    by_cases hj : rate j = 0 <;> simp [limitCoeff, hj]
  have hconstant := (equilibria_iff_constant G hG limit).mp hker
  have hsum : (∑ i, limit i) = ∑ i, x 0 i := by
    have h := tendsto_finsetSum Finset.univ fun i _ => tendsto_pi_nhds.mp hlim i
    have h₀ : Tendsto (fun t => ∑ i, x t i) atTop (𝓝 (∑ i, x 0 i)) :=
      tendsto_const_nhds.congr fun t => total_conserved G hx 0 t
    exact tendsto_nhds_unique h h₀
  have hmean : limit = fun _ => (∑ i, x 0 i) / (Fintype.card V : ℝ) := by
    funext i
    have hcard : (Fintype.card V : ℝ) ≠ 0 := by positivity
    apply (eq_div_iff hcard).mpr
    rw [← hsum]
    simp [hconstant _ i, mul_comm]
  exact hmean ▸ hlim

end Unification.GraphConsensus

#print axioms Unification.GraphConsensus.mean_conserved
#print axioms Unification.GraphConsensus.equilibria_iff_constant
#print axioms Unification.GraphConsensus.energy_eq_edge_sum
#print axioms Unification.GraphConsensus.energy_nonneg
#print axioms Unification.GraphConsensus.total_conserved
#print axioms Unification.GraphConsensus.energy_derivative
#print axioms Unification.GraphConsensus.disconnected_two_clocks
#print axioms Unification.GraphConsensus.tends_to_mean
