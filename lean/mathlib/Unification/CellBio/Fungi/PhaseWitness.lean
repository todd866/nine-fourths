import Unification.CellBio.Fungi.PhaseDrift
import Mathlib.Data.Fin.VecNotation

/-!
# Equal harmonic magnitudes and different instantaneous slopes

Two eight-cell configurations place all phase estimates on the cardinal
axes. Their squared first and second harmonic magnitudes agree exactly.
Any two equal-rate Kuramoto trajectories passing through them at unit
coupling have different instantaneous derivatives of squared coherence.
-/

noncomputable section
namespace CellBio.Fungi.PhaseWitness
open Unification.AlignmentArrow CellBio.Fungi.PhaseDrift

/-- Four east, two west, one north and one south. -/
def first : Fin 8 → ℝ :=
  ![0, 0, 0, 0, Real.pi, Real.pi, Real.pi/2, -(Real.pi/2)]

/-- Two east, three north and three south. -/
def second : Fin 8 → ℝ :=
  ![0, 0, Real.pi/2, Real.pi/2, Real.pi/2, -(Real.pi/2), -(Real.pi/2), -(Real.pi/2)]

private theorem values (θ : Fin 8 → ℝ) (q : ℝ)
    (hc : ∑ i, Real.cos (θ i) = 2) (hs : ∑ i, Real.sin (θ i) = 0)
    (h₂ : ∑ i, Real.cos (2*θ i) = q) (hs₂ : ∑ i, Real.sin (2*θ i) = 0) :
    orderParamSq θ = 1/16 ∧ orderParamSq (fun i => 2*θ i) = q^2/64 ∧
    projection θ = q/128 := by
  have h := cartesian (by decide : 1 ≤ 8) θ
  have hd := cartesian (by decide : 1 ≤ 8) (fun i => 2*θ i)
  rw [hc, hs] at h
  rw [h₂, hs₂] at hd
  norm_num at h hd
  refine ⟨by linarith, by linarith, ?_⟩
  unfold projection
  simp only [hc, hs, mul_zero, zero_mul, add_zero, ← Finset.mul_sum, h₂]
  norm_num
  <;> ring

theorem first_values :
    orderParamSq first = 1/16 ∧ orderParamSq (fun i => 2*first i) = 4^2/64 ∧
    projection first = 4/128 := by
  apply values first 4
  all_goals norm_num [first, Fin.sum_univ_succ, Real.cos_two_mul, Real.sin_two_mul]

theorem second_values :
    orderParamSq second = 1/16 ∧ orderParamSq (fun i => 2*second i) = (-4)^2/64 ∧
    projection second = -4/128 := by
  apply values second (-4)
  all_goals norm_num [second, Fin.sum_univ_succ, Real.cos_two_mul, Real.sin_two_mul]

theorem same_magnitudes :
    orderParamSq first = orderParamSq second ∧
    orderParamSq (fun i => 2*first i) = orderParamSq (fun i => 2*second i) := by
  rw [first_values.1, second_values.1, first_values.2.1, second_values.2.1]
  norm_num

theorem distinct_slopes (a b : ℝ → Fin 8 → ℝ) (t ω : ℝ)
    (ha : a t = first) (hb : b t = second)
    (ma : ∀ i, HasDerivAt (fun u => a u i)
      (kuramotoField 1 (fun _ => ω) (a t) i) t)
    (mb : ∀ i, HasDerivAt (fun u => b u i)
      (kuramotoField 1 (fun _ => ω) (b t) i) t) :
    HasDerivAt (fun u => orderParamSq (a u)) (1/32) t ∧
    HasDerivAt (fun u => orderParamSq (b u)) (3/32) t := by
  have p := slope (by decide) a 1 ω t ma
  have q := slope (by decide) b 1 ω t mb
  rw [ha, first_values.1, first_values.2.2] at p
  rw [hb, second_values.1, second_values.2.2] at q
  constructor
  · convert p using 1 <;> norm_num
  · convert q using 1 <;> norm_num

#print axioms first_values
#print axioms second_values
#print axioms same_magnitudes
#print axioms distinct_slopes
end CellBio.Fungi.PhaseWitness
