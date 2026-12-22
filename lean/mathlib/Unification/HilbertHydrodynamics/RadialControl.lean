import Unification.HilbertHydrodynamics.ContinuousLadder
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique

/-!
# A bounded auxiliary equation

Dividing the field by (1 + ‖x‖)² gives global bounds. Conservation will
make this factor constant along each trajectory, so it can be removed.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts
open scoped RealInnerProductSpace NNReal

def compress (x : l2) := (1 + ‖x‖)⁻¹ • x

theorem decompress (x : l2) : (1 + ‖x‖) • compress x = x :=
  smul_inv_smul₀ (by positivity) _

theorem compress_norm (x : l2) : ‖compress x‖ ≤ 1 := by
  rw [compress, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact le_add_of_nonneg_left zero_le_one

theorem compress_sub (x y : l2) : ‖compress x - compress y‖ ≤ 2 * ‖x - y‖ := by
  have h : (1 + ‖x‖) • (compress x - compress y) =
      (x - y) + (‖y‖ - ‖x‖) • compress y := by
    rw [smul_sub, decompress]
    have hy := decompress y
    rw [add_smul, one_smul] at hy
    rw [add_smul, one_smul, sub_smul]
    have eq : x - y = x - (compress y + ‖y‖ • compress y) := by rw [hy]
    rw [eq]
    abel
  have b : ‖(‖y‖ - ‖x‖) • compress y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (compress_norm y)).trans
      (abs_norm_sub_norm_le _ _)
  calc
    _ ≤ (1 + ‖x‖) * ‖compress x - compress y‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
    _ = ‖(1 + ‖x‖) • (compress x - compress y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ _ := by
      rw [h, two_mul]
      exact (norm_add_le _ _).trans (add_le_add le_rfl b)

def slowField (x : l2) := velocity (compress x)

theorem slow_norm (x : l2) : ‖slowField x‖ ≤ 2 := by
  refine (exchange_bound _ _).trans ?_
  exact mul_le_of_le_one_right (by norm_num)
    ((mul_le_of_le_one_right (norm_nonneg _) (compress_norm x)).trans (compress_norm x))

theorem slow_lipschitz : LipschitzWith 8 slowField := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  refine (velocity_bound (compress x) (compress y)).trans ?_
  calc
    _ ≤ 2 * (1 + 1) * (2 * ‖x - y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (compress_norm x) (compress_norm y))
        (by norm_num)) (compress_sub x y) (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num; ring

theorem slow_factor (x : l2) : slowField x = ((1 + ‖x‖)⁻¹ ^ 2) • velocity x :=
  velocity_scale _ _

theorem tangent_norm {f : l2 → l2} (hf : ∀ x, ⟪x, f x⟫ = 0)
    {x : ℝ → l2} (h : ∀ t, HasDerivAt x (f (x t)) t) (t : ℝ) :
    ‖x t‖ = ‖x 0‖ := by
  have d (s : ℝ) : HasDerivAt (fun r => ‖x r‖ ^ 2) 0 s := by
    simpa only [hf, mul_zero] using (h s).norm_sq
  have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

def Evolves (x : ℝ → l2) : Prop := ∀ t, HasDerivAt x (velocity (x t)) t

theorem evolution_norm {x : ℝ → l2} (h : Evolves x) (t : ℝ) : ‖x t‖ = ‖x 0‖ :=
  tangent_norm velocity_tangent h t

theorem evolution_unique {x y : ℝ → l2} (hx : Evolves x) (hy : Evolves y) (h : x 0 = y 0) :
    x = y := by
  let K : ℝ≥0 := ⟨2 * (‖x 0‖ + ‖x 0‖), by positivity⟩
  let S := {z : l2 | ‖z‖ = ‖x 0‖}
  have lip : LipschitzOnWith K velocity S := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro z hz w hw
    have hz' : ‖z‖ = ‖x 0‖ := hz
    have hw' : ‖w‖ = ‖x 0‖ := hw
    have hzw := velocity_bound z w
    rw [hz', hw'] at hzw
    exact hzw
  exact ODE_solution_unique_univ (v := fun _ => velocity) (s := fun _ => S) (fun _ => lip)
    (fun t => ⟨hx t, evolution_norm hx t⟩)
    (fun t => ⟨hy t, (evolution_norm hy t).trans (congrArg norm h.symm)⟩) h

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.decompress
#print axioms HilbertSpine.Harmonic.compress_norm
#print axioms HilbertSpine.Harmonic.compress_sub
#print axioms HilbertSpine.Harmonic.slow_norm
#print axioms HilbertSpine.Harmonic.slow_lipschitz
#print axioms HilbertSpine.Harmonic.slow_factor
#print axioms HilbertSpine.Harmonic.tangent_norm
#print axioms HilbertSpine.Harmonic.evolution_norm
#print axioms HilbertSpine.Harmonic.evolution_unique
