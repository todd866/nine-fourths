import Unification.Geometry

/-! Scale the argument of every metric component in a single smooth chart.
The metric components have no extra factor. At fixed coordinate resolution
this changes curvature while preserving the metric at corresponding points. -/
namespace SpineCutBudget.Dilation

open Unification.Geometry Matrix Filter
open scoped ContDiff Topology
noncomputable section

variable {d : ℕ} (a : ℝ) (m : Unification.Geometry.Metric d)

def pull (a : ℝ) : Scalar d →+* Scalar d where
  toFun f := ⟨fun p => f.val (a • p),
    (show ContDiff ℝ ∞ f.val from f.property).comp (by fun_prop)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem partial_pull (i : Fin d) (f : Scalar d) :
    D i (pull a f) = C a * pull a (D i f) := by
  apply Subtype.ext
  funext p
  let L : Vec d →L[ℝ] Vec d := a • ContinuousLinearMap.id ℝ _
  change fderiv ℝ (f.val ∘ L) p _ = a * fderiv ℝ f.val (L p) (Pi.single i 1)
  have diff := (show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp)
  rw [fderiv_comp _ (diff _) (L.differentiableAt),L.fderiv,ContinuousLinearMap.comp_apply]
  simp [L]

def metric (a : ℝ) (m : Unification.Geometry.Metric d) : Unification.Geometry.Metric d where
  g := m.g.map (pull a)
  inv := m.inv.map (pull a)
  symm i j := congrArg (pull a) (m.symm i j)
  invSymm i j := congrArg (pull a) (m.invSymm i j)
  inverse := by
    change (pull a).mapMatrix m.g * (pull a).mapMatrix m.inv = _
    rw [← map_mul,m.inverse,map_one]

theorem normal {p : Vec d} (n : NormalAt m (a • p)) : NormalAt (metric a m) p where
  metric_at := n.metric_at
  dg_zero i b c := by
    change ev p (D i (pull a _)) = _
    rw [partial_pull,map_mul]
    change _ * ev (a • p) (D i (m.g b c)) = _
    rw [n.dg_zero,mul_zero]

theorem connection (i j k : Fin d) :
    gamma (metric a m) i j k = C a * pull a (gamma m i j k) := by
  simp only [gamma,firstKind,metric,Matrix.map_apply,partial_pull,map_sum,map_mul,map_add,map_sub,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [show pull a (C (1/2) : Scalar d) = C (1/2) by rfl]
  ring

theorem curvature (i j : Fin d) :
    ricci (metric a m) i j = C a ^ 2 * pull a (ricci m i j) := by
  simp only [ricci,riemann,connection,D_mul,D_const,zero_mul,zero_add,partial_pull,
    map_sum,map_add,map_sub,map_mul,Finset.mul_sum,mul_add,mul_sub]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro e _
    ring

theorem scalar (i : Fin d) :
    D i (scalarCurvature (metric a m)) =
      C a ^ 3 * pull a (D i (scalarCurvature m)) := by
  have eq : scalarCurvature (metric a m) = C a ^ 2 * pull a (scalarCurvature m) := by
    simp only [scalarCurvature,metric,Matrix.map_apply,map_sum,map_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    change pull a (m.inv b c) * ricci (metric a m) b c = _
    rw [curvature]
    ring
  rw [eq,D_mul,partial_pull,pow_two,D_mul,D_const]
  ring

def velocity (a : ℝ) (k : Velocity d) : Velocity d := fun i => pull a (k i)

theorem strain (k : Velocity d) (i j : Fin d) :
    deformation (metric a m) (velocity a k) i j =
      C a * pull a (deformation m k i j) := by
  simp only [deformation,velocity,connection,partial_pull,map_add,map_sum,map_mul,
    mul_add,Finset.mul_sum,mul_assoc]

theorem accel (k : Velocity d) (i : Fin d) :
    acceleration (metric a m) (velocity a k) i = C a * pull a (acceleration m k i) := by
  simp only [acceleration,strain,map_sum,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  unfold velocity
  ring

def generator {p u : Vec d} (q : Equilibrium m (a • p) u) :
    Equilibrium (metric a m) p u where
  k := velocity a q.k
  tangent := q.tangent
  nonzero := q.nonzero
  null_near := by
    have eq : tangentSquare (metric a m) (velocity a q.k) = pull a (tangentSquare m q.k) := by
      simp only [tangentSquare,metric,Matrix.map_apply,velocity,map_sum,map_mul]
    rw [eq]
    exact q.null_near.comp_tendsto (show Tendsto (fun x : Vec d => a • x) (𝓝 p) (𝓝 (a • p))
      from (show Continuous (fun x : Vec d => a • x) by fun_prop).tendsto p)
  geodesic i := by
    rw [accel]
    have cont : Tendsto (fun x : Vec d => a • x) (𝓝 p) (𝓝 (a • p)) :=
      (show Continuous (fun x : Vec d => a • x) by fun_prop).tendsto p
    filter_upwards [cont.eventually (q.geodesic i)] with x hx
    change a * (acceleration m q.k i).val (a • x) = 0
    rw [show (acceleration m q.k i).val (a • x) = 0 from hx,mul_zero]
  screen_zero v hv := by
    obtain ⟨t,h⟩ := q.screen_zero v hv
    have eq : atPoint p (deformation (metric a m) (velocity a q.k)) =
        a • atPoint (a • p) (deformation m q.k) := by
      ext i j
      simp only [atPoint,strain,map_mul]
      rfl
    exact ⟨a * t,by rw [eq,Matrix.smul_mulVec,h,mul_smul]⟩

#print axioms partial_pull
#print axioms metric
#print axioms normal
#print axioms connection
#print axioms curvature
#print axioms scalar
#print axioms strain
#print axioms accel
#print axioms generator

end
end SpineCutBudget.Dilation
