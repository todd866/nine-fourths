import Unification.ReceiverOnset.Model

/-!
# Local updates with different event orders
-/

namespace Unification.ReceiverOnset

/-- One event updates only the indicated coordinate, using the other two as they
stand at that event. -/
inductive Coordinate | x | y | r

noncomputable def update (i : Coordinate) (s : State) : State :=
  match i with
  | .x => ⟨(step s).x, s.y, s.r⟩
  | .y => ⟨s.x, (step s).y, s.r⟩
  | .r => ⟨s.x, s.y, (step s).r⟩

/-- The six possible orders of one update per coordinate. -/
inductive SweepOrder | xyr | xry | yxr | yrx | rxy | ryx

def SweepOrder.events : SweepOrder → List Coordinate
  | .xyr => [.x, .y, .r]
  | .xry => [.x, .r, .y]
  | .yxr => [.y, .x, .r]
  | .yrx => [.y, .r, .x]
  | .rxy => [.r, .x, .y]
  | .ryx => [.r, .y, .x]

noncomputable def runEvents : List Coordinate → State → State
  | [], s => s
  | i :: is, s => runEvents is (update i s)

noncomputable def sweep (o : SweepOrder) := runEvents o.events

/-- On the nonnegative cone, every coordinate update is order-preserving. -/
private structure PosLE (a b : State) : Prop where
  x0 : 0 ≤ a.x
  y0 : 0 ≤ a.y
  r0 : 0 ≤ a.r
  xle : a.x ≤ b.x
  yle : a.y ≤ b.y
  rle : a.r ≤ b.r

private theorem PosLE.trans {a b c : State} (h : PosLE a b) (g : PosLE b c) :
    PosLE a c :=
  ⟨h.x0, h.y0, h.r0, h.xle.trans g.xle, h.yle.trans g.yle, h.rle.trans g.rle⟩

private theorem activation_monotone {a b c A B C : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (la : a ≤ A) (lb : b ≤ B) (lc : c ≤ C) :
    0 ≤ clip (a / 2 + 4*b*c) ∧ clip (a / 2 + 4*b*c) ≤ clip (A / 2 + 4*B*C) := by
  have h := mul_le_mul lb lc hc (hb.trans lb)
  constructor
  · exact (le_min (by norm_num) (by nlinarith [mul_nonneg hb hc])).trans (le_max_right _ _)
  · exact max_le_max le_rfl (min_le_min le_rfl (by nlinarith))

private theorem update_monotone {s t : State} (h : PosLE s t) (i : Coordinate) :
    PosLE (update i s) (update i t) := by
  have x := activation_monotone h.x0 h.y0 h.r0 h.xle h.yle h.rle
  have y := activation_monotone h.y0 h.x0 h.r0 h.yle h.xle h.rle
  have r := activation_monotone h.r0 h.x0 h.y0 h.rle h.xle h.yle
  cases i with
  | x => exact ⟨x.1, h.y0, h.r0, x.2, h.yle, h.rle⟩
  | y => exact ⟨h.x0, y.1, h.r0, h.xle, y.2, h.rle⟩
  | r => exact ⟨h.x0, h.y0, r.1, h.xle, h.yle, r.2⟩

private theorem run_monotone (events : List Coordinate) {s t : State} (h : PosLE s t) :
    PosLE (runEvents events s) (runEvents events t) := by
  induction events generalizing s t with
  | nil => exact h
  | cons i rest ih => exact ih (update_monotone h i)

/-- Common lower bounds for all orders at the ends of the first and second sweeps. -/
private noncomputable def floor0 : State := blank (3/4) (3/4)
private noncomputable def floor1 : State := ⟨3/8, 3/8, 9/16⟩
private noncomputable def floor2 : State := ⟨1, 1, 9/16⟩

private theorem sweep_bounds (o : SweepOrder) :
    PosLE floor1 (sweep o floor0) ∧ PosLE floor2 (sweep o floor1) ∧
    PosLE trained (sweep o floor2) := by
  cases o <;> refine ⟨?_, ?_, ?_⟩ <;> constructor <;>
    norm_num [floor0, floor1, floor2, trained, blank, sweep, SweepOrder.events,
      runEvents, update, step, clip]

private theorem clipped_le_one (z : ℝ) : clip z ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private theorem sweep_capped (o : SweepOrder) (s : State) :
    (sweep o s).x ≤ 1 ∧ (sweep o s).y ≤ 1 ∧ (sweep o s).r ≤ 1 := by
  cases o <;> exact ⟨clipped_le_one _, clipped_le_one _, clipped_le_one _⟩

/-- From a blank receiver and positive inputs of amplitude at least three quarters,
three sweeps reach the aligned fixed point. Each sweep chooses its order independently;
no simultaneous coordinate update occurs. -/
theorem async_acquire_pos (o₁ o₂ o₃ : SweepOrder) {x y : ℝ}
    (hx : 3 / 4 ≤ x) (hy : 3 / 4 ≤ y) :
    sweep o₃ (sweep o₂ (sweep o₁ (blank x y))) = trained := by
  have h0 : PosLE floor0 (blank x y) := ⟨by norm_num [floor0, blank],
    by norm_num [floor0, blank], le_rfl, hx, hy, le_rfl⟩
  have h1 := (sweep_bounds o₁).1.trans (run_monotone o₁.events h0)
  have h2 := (sweep_bounds o₂).2.1.trans (run_monotone o₂.events h1)
  have h3 := (sweep_bounds o₃).2.2.trans (run_monotone o₃.events h2)
  obtain ⟨ux, uy, ur⟩ := sweep_capped o₃ (sweep o₂ (sweep o₁ (blank x y)))
  exact State.ext (le_antisymm ux h3.xle) (le_antisymm uy h3.yle) (le_antisymm ur h3.rle)

/-- Once aligned, any subsequent finite sequence of single-coordinate updates
leaves the state fixed, even a sequence that omits a coordinate. -/
theorem runEvents_trained (is : List Coordinate) : runEvents is trained = trained := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi : update i trained = trained := by
      cases i <;> apply State.ext <;> norm_num [update, trained, step, clip]
    simpa only [runEvents, hi] using ih

/-- A sign switch commutes with every individual update and hence with any schedule. -/
theorem runEvents_flipY (is : List Coordinate) (s : State) :
    runEvents is (flipY s) = flipY (runEvents is s) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    have hi : update i (flipY s) = flipY (update i s) := by
      cases i <;> simp only [update, step_flipY] <;> rfl
    simpa only [runEvents, hi] using ih (update i s)

theorem async_acquire_negY (o₁ o₂ o₃ : SweepOrder) {x y : ℝ}
    (hx : 3 / 4 ≤ x) (hy : 3 / 4 ≤ y) :
    sweep o₃ (sweep o₂ (sweep o₁ (blank x (-y)))) = flipY trained := by
  have he : blank x (-y) = flipY (blank x y) := by simp [blank, flipY]
  simp only [he, sweep, runEvents_flipY]
  exact congrArg flipY (async_acquire_pos o₁ o₂ o₃ hx hy)

/-- The nine-event uniform bound is attained: in this schedule the receiver still
has amplitude 27/32 after event eight. -/
theorem eight_events_can_be_insufficient :
    (runEvents [.x, .y] (sweep .rxy (sweep .xyr (blank (3/4) (3/4))))).r = 27 / 32 := by
  norm_num [sweep, SweepOrder.events, runEvents, update, blank, step, clip]

private noncomputable def smallFixed : State := ⟨1/8, 1/8, 1/8⟩

private theorem smallFixed_stays (is : List Coordinate) : runEvents is smallFixed = smallFixed := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
    have hi : update i smallFixed = smallFixed := by
      cases i <;> apply State.ext <;> norm_num [update, smallFixed, step, clip]
    simpa only [runEvents, hi] using ih

/-- Eventual scheduling of every coordinate does not guarantee acquisition. Delaying
the receiver for the first six events lets the input amplitudes decay to 3/32. All
subsequent trajectories, including indefinitely repeated round-robin sweeps, stay
below the fixed upper bound 1/8 at the receiver. -/
theorem receiver_starvation (is : List Coordinate) :
    (runEvents is (runEvents [.x, .y, .x, .y, .x, .y] (blank (3/4) (3/4)))).r ≤ 1/8 := by
  have hprefix : runEvents [.x, .y, .x, .y, .x, .y] (blank (3/4) (3/4)) =
      blank (3/32) (3/32) := by
    apply State.ext <;> norm_num [runEvents, update, blank, step, clip]
  have hlo : PosLE (blank (3/32) (3/32)) smallFixed := by
    constructor <;> norm_num [blank, smallFixed]
  have h := (run_monotone is hlo).rle
  rw [smallFixed_stays] at h
  rw [hprefix]
  exact h

end Unification.ReceiverOnset
