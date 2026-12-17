import Unification.FoldOpenOscillator

/-!
# An open common motion with a fixed relation

Two populations experience a force at their midpoint and a linear
restoring force in their separation. The relative dynamics are unique
at zero separation even though the common dynamics can branch.
-/

namespace FoldSharedMotion
noncomputable section
open Real FoldOpenOscillator

/-- Symmetric instantaneous coupling, with no sampled state. -/
def Coupled (κ : ℝ) (x u y v : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (u t) t ∧ HasDerivAt y (v t) t ∧
    HasDerivAt u (force ((x t + y t)/2) - κ/2 * (x t - y t)) t ∧
    HasDerivAt v (force ((x t + y t)/2) + κ/2 * (x t - y t)) t

variable {κ : ℝ} {x u y v : ℝ → ℝ}

theorem lift (κ : ℝ) (m : Motion x u) : Coupled κ x u x u := by
  intro t
  obtain ⟨p,q⟩ := m t
  have eq : (x t + x t)/2 = x t := by ring
  simp only [eq, sub_self, mul_zero, sub_zero, add_zero]
  exact ⟨p,p,q,q⟩

theorem reverse (h : Coupled κ x u y v) :
    Coupled κ (fun t => x (-t)) (fun t => -u (-t))
      (fun t => y (-t)) (fun t => -v (-t)) := by
  intro t
  have ht : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  obtain ⟨hx,hy,hu,hv⟩ := h (-t)
  refine ⟨?_,?_,?_,?_⟩
  · simpa [Function.comp_def] using! hx.comp t ht
  · simpa [Function.comp_def] using! hy.comp t ht
  · simpa [Function.comp_def] using! (hu.comp t ht).neg
  · simpa [Function.comp_def] using! (hv.comp t ht).neg

/-- All solutions conserve the squared velocity difference plus
the stiffness times the squared position difference. -/
theorem separation (h : Coupled κ x u y v) (s t : ℝ) :
    (u t - v t)^2 + κ * (x t - y t)^2 = (u s - v s)^2 + κ * (x s - y s)^2 := by
  let E := fun r => (u r - v r)^2 + κ * (x r - y r)^2
  have zero (r : ℝ) : HasDerivAt E 0 r := by
    obtain ⟨hx,hy,hu,hv⟩ := h r
    have d := ((hu.sub hv).pow 2).add (((hx.sub hy).pow 2).const_mul κ)
    convert d using 1
    norm_num
    ring
  exact is_const_of_deriv_eq_zero (fun r => (zero r).differentiableAt)
    (fun r => (zero r).deriv) t s

/-- Sharing the initial state forces agreement along every allowed
joint trajectory. No choice of common future is made here. -/
theorem stay_together (h : Coupled κ x u y v) (hk : 0 < κ) (s : ℝ)
    (pos : x s = y s) (vel : u s = v s) (t : ℝ) :
    x t = y t ∧ u t = v t := by
  have e := separation h s t
  rw [pos, vel, sub_self, sub_self] at e
  have a : 0 ≤ κ * (x t - y t)^2 := by positivity
  have b : (x t - y t)^2 = 0 := by
    apply (mul_eq_zero.mp (show κ * (x t - y t)^2 = 0 by nlinarith [sq_nonneg (u t-v t)])).resolve_left
    exact hk.ne'
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp b), sub_eq_zero.mp
    (sq_eq_zero_iff.mp (show (u t - v t)^2 = 0 by nlinarith))⟩

/-- Each index supplies one possible rest or pulse history. The index
set can be finite or infinite. The word labels solutions only. -/
theorem all_patterns {ι : Type*} (κ : ℝ) (b : ι → Bool) :
    ∃ X V : ι → ℝ → ℝ, (∀ i, Coupled κ (X i) (V i) (X i) (V i)) ∧
      (∀ i t, t ≤ 0 ∨ 2*π ≤ t → X i t = 0 ∧ V i t = 0) ∧
      (∀ i, X i π = if b i then 4 else 0) ∧
      (∀ i t, energy (X i t) (V i t) = 0) := by
  refine ⟨fun i => if b i then pulse else 0, fun i => if b i then pulseSpeed else 0,
    fun i => ?_, fun i t hr => ?_, fun i => ?_, fun i t => ?_⟩
  · by_cases h : b i = true
    · simpa [h] using lift κ pulse_motion
    · simpa [h] using lift κ rest
  · by_cases h : b i = true
    · simpa [h] using (hr.elim (before t) (after t))
    · simp [h]
  · by_cases h : b i = true <;> simp [h, peak.1]
  · by_cases h : b i = true
    · simpa [h] using pulse_energy t
    · simp [h, energy]

end
end FoldSharedMotion
