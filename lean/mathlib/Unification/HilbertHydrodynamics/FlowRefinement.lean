import Unification.HilbertHydrodynamics.CycleEstimate
import Unification.HilbertHydrodynamics.ContinuousEvolution
import Unification.HilbertHydrodynamics.FlowEstimate
import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# From small alternating steps to simultaneous evolution

The coordinate estimate is uniform in the site. No spectral cutoff or
positivity assumption is used. The exponential factor is for a fixed
elapsed time and gives no estimate uniform over the infinite future.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology Unification.BitFromIt.FiniteLifts

def errorBudget (h R : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1 + 4*h*R) * errorBudget h R n + 30*h^2*R^3

theorem budget_bound {h R : ℝ} (hh : 0 < h) (hr : 0 ≤ R) (n : ℕ) :
    errorBudget h R n ≤ (n : ℝ) * (30*h^2*R^3) * Real.exp (n * (4*h*R)) := by
  have hg := discrete_gronwall (u := errorBudget h R) (b := fun _ => 30*h^2*R^3)
    (c := fun _ => 4*h*R) (n₀ := 0) (n := n) le_rfl
    (fun k _ => (errorBudget.eq_2 h R k).le)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (Nat.zero_le _)
  simpa [errorBudget, nsmul_eq_mul] using hg

theorem iterate_error (u : l2) {h : ℝ} (hh : 0 < h) (n i : ℕ) :
    |(scaledStep h)^[n] u i - stream u (n*h) i| ≤ errorBudget h ‖u‖ n := by
  induction n generalizing i with
  | zero => simp [stream_zero, errorBudget]
  | succ n ih =>
    let t := (n:ℝ) * h
    let v := (scaledStep h)^[n] u
    have est := cycle_estimate hh v (stream u t) (scaled_repeat h u n).le
      (stream_norm u t).le ih i
    have f := flow_estimate (stream_evolves u) (stream_norm u 0).le t hh.le
    have exactStep : |stream u (t+h) i - stream u t i - h * velocity (stream u t) i|
        ≤ 8 * h ^ 2 * ‖u‖ ^ 3 := (entry_le _ i).trans f
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, errorBudget]
    change |scaledStep h v i - stream u (t+h) i| ≤ _
    have A := abs_le.mp est
    have B := abs_le.mp exactStep
    have C : |v i - stream u t i| ≤ errorBudget h ‖u‖ n := ih i
    apply abs_le.mpr
    constructor <;> linarith only [A.1,A.2,B.1,B.2,(abs_le.mp C).1,(abs_le.mp C).2]

def refineCycle (u : l2) (T : ℝ) (n : ℕ) : l2 := (scaledStep (T/n))^[n] u

theorem refinement_bound (u : l2) {T : ℝ} (ht : 0 < T) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    |refineCycle u T n i - stream u T i| ≤
      (30 * T^2 * ‖u‖^3 * Real.exp (4*T*‖u‖)) / n := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have e := (iterate_error u (div_pos ht pn) n i).trans
    (budget_bound (div_pos ht pn) (norm_nonneg _) n)
  rw [mul_div_cancel₀ _ pn.ne',
    show (n:ℝ) * (4 * (T/n) * ‖u‖) = 4 * T * ‖u‖ by field_simp] at e
  exact e.trans (le_of_eq (by field_simp))

theorem refine_coordinate (u : l2) {T : ℝ} (ht : 0 < T) (i : ℕ) :
    Tendsto (fun n => refineCycle u T n i) atTop (𝓝 (stream u T i)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_gt_atTop (0:ℕ)).mono fun n hn => by
      rw [Real.dist_eq]
      exact refinement_bound u ht hn i)
    (tendsto_const_div_atTop_nhds_zero_nat (30 * T^2 * ‖u‖^3 * Real.exp (4*T*‖u‖)))

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.budget_bound
#print axioms HilbertSpine.Harmonic.iterate_error
#print axioms HilbertSpine.Harmonic.refinement_bound
#print axioms HilbertSpine.Harmonic.refine_coordinate
