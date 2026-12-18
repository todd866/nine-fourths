import Unification.FoldOpenOscillator
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Two ways to make the same oscillator deterministic

Round the square root on the nonnegative half line. Two constant forces
differing by 2ε select rest and a full periodic orbit. Both forces tend
pointwise to the same law as ε tends to zero.
-/

namespace FoldRegularChoice
noncomputable section
open Real Set Filter Topology FoldOpenOscillator

def rounded (ε bias x : ℝ) := 6*(1+ε)*(Real.sqrt (x+ε^2)-ε) - 4*x + bias

theorem same_limit (x c : ℝ) :
    Tendsto (fun ε => rounded ε (c*ε) x) (𝓝 0) (𝓝 (force x)) := by
  have h : Continuous (fun ε => rounded ε (c*ε) x) := by unfold rounded; fun_prop
  simpa [rounded, force] using h.tendsto 0

theorem gap (ε x : ℝ) : rounded ε (2*ε) x - rounded ε 0 x = 2*ε := by
  unfold rounded
  ring

private theorem bound {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : ℝ) :
    |rounded ε a x - rounded ε a y| ≤ (6*(1+ε)/ε + 4) * |x-y| := by
  let u := Real.sqrt (x+ε^2)
  let v := Real.sqrt (y+ε^2)
  have hu : ε ≤ u := Real.le_sqrt_of_sq_le (by linarith)
  have hv : ε ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have eq : (u-v)*(u+v) = x-y := by
    have hu2 : u^2 = x+ε^2 := Real.sq_sqrt (by positivity)
    have hv2 : v^2 = y+ε^2 := Real.sq_sqrt (by positivity)
    nlinarith
  have e : |u-v| ≤ |x-y|/ε := by
    rw [le_div_iff₀ hε]
    calc
      _ ≤ |u-v| * |u+v| := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact le_trans (by linarith : ε ≤ u+v) (le_abs_self _)
      _ = _ := by rw [← abs_mul, eq]
  rw [show rounded ε a x - rounded ε a y = 6*(1+ε)*(u-v) - 4*(x-y) by
    unfold rounded u v; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul (4:ℝ) (x-y), abs_of_pos (show 0 < 6*(1+ε) by positivity),
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ 6*(1+ε)*(|x-y|/ε) + 4*|x-y| := by gcongr
    _ = _ := by ring

/-- Fixing the bias gives at most one forward solution in the physical
domain. The estimate need not stay bounded as ε tends to zero. -/
theorem unique {ε a : ℝ} (hε : 0 < ε) {x u y v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (u t) t ∧ HasDerivAt u (rounded ε a (x t)) t)
    (hy : ∀ t, HasDerivAt y (v t) t ∧ HasDerivAt v (rounded ε a (y t)) t)
    (px : ∀ t, 0 ≤ t → 0 ≤ x t) (py : ∀ t, 0 ≤ t → 0 ≤ y t)
    (h : x 0 = y 0) (k : u 0 = v 0) (t : ℝ) (ht : 0 ≤ t) :
    x t = y t ∧ u t = v t := by
  let f := fun r => (x r-y r, u r-v r)
  let df := fun r => (u r-v r, rounded ε a (x r)-rounded ε a (y r))
  let K := 6*(1+ε)/ε + 4
  have hf (r : ℝ) : HasDerivAt f (df r) r :=
    ((hx r).1.sub (hy r).1).prodMk ((hx r).2.sub (hy r).2)
  have init : f 0 = 0 := by simp [f, h, k]
  have est (r : ℝ) (hr : r ∈ Ico 0 t) : ‖df r‖ ≤ K * ‖f r‖ := by
    have hK : 1 ≤ K := by
      have : 0 ≤ 6*(1+ε)/ε := by positivity
      unfold K
      linarith
    simp only [df, f, Prod.norm_def, Real.norm_eq_abs]
    apply max_le
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hK)
    · exact (bound hε (px r hr.1) (py r hr.1) a).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hK))
  have z := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (show ContinuousOn f (Icc 0 t) from fun r _ => (hf r).continuousAt.continuousWithinAt)
    (fun r _ => (hf r).hasDerivWithinAt) init est t ⟨ht, le_rfl⟩
  simpa [f, Prod.ext_iff, sub_eq_zero] using z

def path (ε t : ℝ) := orbit t + 2*ε*(1-Real.cos t)
def velocity (ε t : ℝ) := speed t + 2*ε*Real.sin t

theorem moving {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (path ε) (velocity ε t) t ∧
    HasDerivAt (velocity ε) (rounded ε (2*ε) (path ε t)) t := by
  have c : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have s : Real.sqrt (path ε t + ε^2) = 1 - Real.cos t + ε := by
    rw [show path ε t + ε^2 = (1 - Real.cos t + ε)^2 by unfold path orbit; ring]
    exact Real.sqrt_sq (by linarith)
  constructor
  · simpa only [neg_neg] using! (oscillates t).1.add
      (((Real.hasDerivAt_cos t).const_sub (1:ℝ)).const_mul (2*ε))
  · have he : rounded ε (2*ε) (path ε t) = force (orbit t) + 2*ε*Real.cos t := by
      rw [rounded, s, force, path, orbit, Real.sqrt_sq c]
      ring
    rw [he]
    exact (oscillates t).2.add ((Real.hasDerivAt_sin t).const_mul (2*ε))

theorem stationary {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 t ∧
    HasDerivAt (fun _ : ℝ => (0:ℝ)) (rounded ε 0 0) t := by
  rw [show rounded ε 0 0 = 0 by simp [rounded, Real.sqrt_sq hε.le]]
  exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

/-- The same initial data, and a separation of at least four at π.
The competing laws can be arbitrarily close at every position. -/
theorem selection {ε : ℝ} (hε : 0 < ε) {x u y v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (u t) t ∧ HasDerivAt u (rounded ε 0 (x t)) t)
    (hy : ∀ t, HasDerivAt y (v t) t ∧ HasDerivAt v (rounded ε (2*ε) (y t)) t)
    (px : ∀ t, 0 ≤ t → 0 ≤ x t) (py : ∀ t, 0 ≤ t → 0 ≤ y t)
    (x0 : x 0 = 0) (u0 : u 0 = 0) (y0 : y 0 = 0) (v0 : v 0 = 0) :
    x π = 0 ∧ y π = 4+4*ε := by
  have pp (t : ℝ) (_ : 0 ≤ t) : 0 ≤ path ε t := by
    have c : 0 ≤ 1-Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
    unfold path orbit
    positivity
  have s := unique (y := fun _ => 0) (v := fun _ => 0) hε hx (stationary hε)
    px (fun _ _ => le_rfl) x0 u0 π Real.pi_pos.le
  have m := unique hε hy (moving hε) py pp (by simp [y0, path, orbit])
    (by simp [v0, velocity, speed]) π Real.pi_pos.le
  refine ⟨s.1, m.1.trans ?_⟩
  rw [path, orbit, Real.cos_pi]
  ring

end
end FoldRegularChoice
