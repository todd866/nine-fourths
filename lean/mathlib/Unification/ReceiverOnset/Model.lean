import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formation from a neutral contact

Two bounded activities `x`, `y` interact through a signed amplitude `r`. The
same reciprocal product forms the contact and lets it steer later activity.
The initial receiver can be zero. The local interaction is supplied throughout.
-/

namespace Unification.ReceiverOnset

@[ext] structure State where
  x : ℝ
  y : ℝ
  r : ℝ

def clip (z : ℝ) : ℝ := max (-1) (min 1 z)

noncomputable def step (s : State) : State :=
  ⟨clip (s.x / 2 + 4 * s.y * s.r),
   clip (s.y / 2 + 4 * s.x * s.r),
   clip (s.r / 2 + 4 * s.x * s.y)⟩

def blank (x y : ℝ) : State := ⟨x, y, 0⟩
def trained : State := ⟨1, 1, 1⟩

def flipX (s : State) : State := ⟨-s.x, s.y, -s.r⟩
def flipY (s : State) : State := ⟨s.x, -s.y, -s.r⟩

theorem clip_of_one_le {z : ℝ} (hz : 1 ≤ z) : clip z = 1 := by
  unfold clip
  rw [min_eq_left hz, max_eq_right (by norm_num)]

theorem clip_of_le_neg_one {z : ℝ} (hz : z ≤ -1) : clip z = -1 := by
  unfold clip
  rw [min_eq_right (by linarith), max_eq_left hz]

theorem clip_of_mem {z : ℝ} (hlo : -1 ≤ z) (hhi : z ≤ 1) : clip z = z := by
  unfold clip
  rw [min_eq_right hhi, max_eq_right hlo]

theorem clip_neg (z : ℝ) : clip (-z) = -clip z := by
  rcases le_total z (-1) with h | h
  · rw [clip_of_one_le (by linarith), clip_of_le_neg_one h, neg_neg]
  rcases le_total 1 z with h' | h'
  · rw [clip_of_le_neg_one (by linarith), clip_of_one_le h']
  · rw [clip_of_mem (by linarith) (by linarith), clip_of_mem h h']

theorem step_flipX (s : State) : step (flipX s) = flipX (step s) := by
  apply State.ext <;> dsimp [step, flipX]
  · rw [← clip_neg]; congr 1; ring
  · congr 1; ring
  · rw [← clip_neg]; congr 1; ring

theorem step_flipY (s : State) : step (flipY s) = flipY (step s) := by
  apply State.ext <;> dsimp [step, flipY]
  · congr 1; ring
  · rw [← clip_neg]; congr 1; ring
  · rw [← clip_neg]; congr 1; ring

theorem trained_fixed : step trained = trained := by
  apply State.ext <;> norm_num [step, trained, clip]

private theorem clipped_lower {w z : ℝ} (hw : w ≤ 1) (hz : w ≤ z) : w ≤ clip z :=
  (le_min hw hz).trans (le_max_right _ _)

private theorem saturates_on_next_step {s : State} (hx : 23 / 64 ≤ s.x)
    (hy : 23 / 64 ≤ s.y) (hr : s.r = 1) : step s = trained := by
  have hxy := mul_le_mul hx hy (by norm_num : (0 : ℝ) ≤ 23 / 64) (by linarith : 0 ≤ s.x)
  apply State.ext <;> dsimp [step, trained] <;> apply clip_of_one_le <;> rw [hr] <;> nlinarith

/-- A box around the blank-receiver initial face belongs to the positive basin.
The residual receiver is allowed to have either sign. -/
theorem acquire_perturbed {x y r : ℝ} (hx : 3 / 4 ≤ x) (hx' : x ≤ 1)
    (hy : 3 / 4 ≤ y) (hy' : y ≤ 1) (hr : |r| ≤ 1 / 256) :
    step (step ⟨x, y, r⟩) = trained := by
  obtain ⟨hrlo, _⟩ := abs_le.mp hr
  have hxr := mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ r + 1 / 256)
  have hyr := mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ r + 1 / 256)
  have hxy := mul_le_mul hx hy (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith : 0 ≤ x)
  apply saturates_on_next_step
  · exact clipped_lower (by norm_num) (by dsimp [step]; nlinarith)
  · exact clipped_lower (by norm_num) (by dsimp [step]; nlinarith)
  · exact clip_of_one_le (by dsimp [step]; nlinarith)

theorem acquire_pos {x y : ℝ} (hx : 3 / 4 ≤ x) (hx' : x ≤ 1)
    (hy : 3 / 4 ≤ y) (hy' : y ≤ 1) : step (step (blank x y)) = trained :=
  acquire_perturbed hx hx' hy hy' (by norm_num)

theorem acquire_negX {x y : ℝ} (hx : 3 / 4 ≤ x) (hx' : x ≤ 1)
    (hy : 3 / 4 ≤ y) (hy' : y ≤ 1) :
    step (step (blank (-x) y)) = flipX trained := by
  have h : blank (-x) y = flipX (blank x y) := by simp [blank, flipX]
  rw [h, step_flipX, step_flipX, acquire_pos hx hx' hy hy']

theorem acquire_negY {x y : ℝ} (hx : 3 / 4 ≤ x) (hx' : x ≤ 1)
    (hy : 3 / 4 ≤ y) (hy' : y ≤ 1) :
    step (step (blank x (-y))) = flipY trained := by
  have h : blank x (-y) = flipY (blank x y) := by simp [blank, flipY]
  rw [h, step_flipY, step_flipY, acquire_pos hx hx' hy hy']

theorem flipX_trained_fixed : step (flipX trained) = flipX trained := by
  rw [step_flipX, trained_fixed]

theorem flipY_trained_fixed : step (flipY trained) = flipY trained := by
  rw [step_flipY, trained_fixed]

end Unification.ReceiverOnset

#print axioms Unification.ReceiverOnset.acquire_perturbed
#print axioms Unification.ReceiverOnset.acquire_negY
