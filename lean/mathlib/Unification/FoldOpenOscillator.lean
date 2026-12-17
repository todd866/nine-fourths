import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Rest and a complete oscillation from the same state

The law is autonomous. Its restoring term is continuous and fails local
Lipschitz regularity at the origin. A pulse can start and end at rest.
-/

namespace FoldOpenOscillator
noncomputable section
open Real Set Filter Topology

def force (x : ℝ) : ℝ := 6 * Real.sqrt x - 4*x

def energy (x v : ℝ) : ℝ := v^2/2 + 2*x^2 - 4*x*Real.sqrt x

/-- Position and velocity are the entire state. No extra input or clock
register appears on the right hand side. -/
def Motion (x v : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (force (x t)) t

theorem rest : Motion 0 0 := by
  intro t
  simp [force]

theorem reverse {x v : ℝ → ℝ} (m : Motion x v) :
    Motion (fun t => x (-t)) (fun t => -v (-t)) := by
  intro t
  have ht : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  constructor
  · simpa [Function.comp_def] using (m (-t)).1.comp t ht
  · simpa [Function.comp_def] using! ((m (-t)).2.comp t ht).neg

private def splice (s : ℝ) (f g : ℝ → ℝ) (t : ℝ) := if t ≤ s then f t else g t

private theorem join {f g df dg : ℝ → ℝ} (s : ℝ)
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t)
    (agree : f s = g s) (slope : df s = dg s) (t : ℝ) :
    HasDerivAt (splice s f g) (splice s df dg t) t := by
  rcases lt_trichotomy t s with lt|eq|gt
  · rw [splice, ite_eq_left lt.le]
    apply (hf t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds lt] with y hy
    exact ite_eq_left (le_of_lt hy)
  · subst t
    rw [splice, ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (splice s f g) (df s) (Iic s) s :=
      (hf s).hasDerivWithinAt.congr (fun y hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (splice s f g) (df s) (Ici s) s := by
      rw [slope]
      apply (hg s).hasDerivWithinAt.congr
      · intro y hy
        rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl|h
        · simp [splice, agree]
        exact ite_eq_right (not_le_of_gt h)
      · simpa [splice] using agree
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [splice, ite_eq_right gt.not_ge]
    apply (hg t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds gt] with y hy
    exact ite_eq_right (not_le_of_gt hy)

private theorem combine {x v y w : ℝ → ℝ} (mx : Motion x v) (my : Motion y w)
    (s : ℝ) (pos : x s = y s) (vel : v s = w s) :
    Motion (splice s x y) (splice s v w) := by
  intro t
  refine ⟨join s (fun t => (mx t).1) (fun t => (my t).1) pos vel t, ?_⟩
  have h := join (df := fun t => force (x t)) (dg := fun t => force (y t))
    s (fun t => (mx t).2) (fun t => (my t).2) vel (congrArg force pos) t
  by_cases ht : t ≤ s <;> simpa [splice, ht] using h

def orbit (t : ℝ) := (1-Real.cos t)^2
def speed (t : ℝ) := 2*(1-Real.cos t)*Real.sin t

private theorem root_orbit (t : ℝ) : Real.sqrt (orbit t) = 1-Real.cos t :=
  Real.sqrt_sq (sub_nonneg.mpr (Real.cos_le_one t))

theorem oscillates : Motion orbit speed := by
  intro t
  have h := (Real.hasDerivAt_cos t).const_sub (1:ℝ)
  constructor
  · convert (h.pow 2) using 1
    · rfl
    · simp [speed]
  · have hv := (h.const_mul 2).mul (Real.hasDerivAt_sin t)
    convert hv using 1
    · rfl
    · rw [force, root_orbit, orbit]
      nlinarith [Real.sin_sq_add_cos_sq t]

theorem orbit_energy (t : ℝ) : energy (orbit t) (speed t) = 0 := by
  rw [energy, root_orbit, orbit, speed]
  linear_combination 2*(1-Real.cos t)^2 * Real.sin_sq_add_cos_sq t

/-- One finite excursion. Outside its interval the entire state is at rest. -/
def pulse := splice 0 0 (splice (2*π) orbit 0)
def pulseSpeed := splice 0 0 (splice (2*π) speed 0)

theorem pulse_motion : Motion pulse pulseSpeed := by
  have tail := combine oscillates rest (2*π) (by simp [orbit]) (by simp [speed])
  exact combine rest tail 0 (by simp [splice, orbit, Real.pi_pos.le])
    (by simp [splice, speed, Real.pi_pos.le])

theorem pulse_energy (t : ℝ) : energy (pulse t) (pulseSpeed t) = 0 := by
  by_cases left : t ≤ 0
  · simp [pulse, pulseSpeed, splice, left, energy]
  by_cases right : t ≤ 2*π
  · simpa only [pulse, pulseSpeed, splice, left, right, ite_false, ite_true] using orbit_energy t
  simp [pulse, pulseSpeed, splice, left, right, energy]

theorem before (t : ℝ) (ht : t ≤ 0) : pulse t = 0 ∧ pulseSpeed t = 0 := by
  simp [pulse, pulseSpeed, splice, ht]

theorem after (t : ℝ) (ht : 2*π ≤ t) : pulse t = 0 ∧ pulseSpeed t = 0 := by
  rcases ht.eq_or_lt with rfl|h
  · simp [pulse, pulseSpeed, splice, orbit, speed]
  have hp : 0 < t := lt_trans (by positivity : 0 < 2*π) h
  simp [pulse, pulseSpeed, splice, h.not_ge, hp.not_ge]

theorem peak : pulse π = 4 ∧ pulseSpeed π = 0 := by
  have h : π ≤ 2*π := by linarith [Real.pi_pos]
  norm_num [pulse, pulseSpeed, splice, Real.pi_pos.not_ge, h, orbit, speed]

/-- Time translation preserves the dynamics. The onset time is arbitrary. -/
theorem wait (τ : ℝ) :
    Motion (fun t => pulse (t-τ)) (fun t => pulseSpeed (t-τ)) := by
  intro t
  have ht : HasDerivAt (fun s : ℝ => s-τ) 1 t := (hasDerivAt_id' t).sub_const τ
  exact ⟨by simpa [Function.comp_def] using (pulse_motion (t-τ)).1.comp t ht,
    by simpa [Function.comp_def] using (pulse_motion (t-τ)).2.comp t ht⟩

/-- No single update on the full phase space realises every admitted
motion over the half period. This concerns the law itself. -/
theorem no_single_update :
    ¬ ∃ F : (ℝ × ℝ) → (ℝ × ℝ), ∀ x v, Motion x v → F (x 0, v 0) = (x π, v π) := by
  rintro ⟨F,h⟩
  have hr := h 0 0 rest
  have hp := h pulse pulseSpeed pulse_motion
  rw [(before 0 le_rfl).1, (before 0 le_rfl).2, peak.1, peak.2] at hp
  simp only [Pi.zero_apply] at hr
  rw [hr] at hp
  norm_num at hp

end
end FoldOpenOscillator
