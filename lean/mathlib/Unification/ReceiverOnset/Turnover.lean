import Unification.ReceiverOnset.Model
import Mathlib.Logic.Function.Iterate

/-!
# Replacement of individual coordinates and allocation at division
-/

namespace Unification.ReceiverOnset.Turnover

/-- Each replacement removes one local activity or the receiving coordinate. -/
inductive Slot where
  | activityX | activityY | receiver

def erase (slot : Slot) (s : State) : State :=
  match slot with
  | .activityX => ⟨0, s.y, s.r⟩
  | .activityY => ⟨s.x, 0, s.r⟩
  | .receiver => ⟨s.x, s.y, 0⟩

/-- Saturated states whose receiver sign is the product of the activity signs. -/
def Corner (s : State) : Prop :=
  s = trained ∨ s = flipX trained ∨ s = flipY trained ∨ s = flipX (flipY trained)

/-- Two undriven updates fully restore any one missing coordinate of any corner. -/
theorem recovers_after_erasure (s : State) (hs : Corner s) (slot : Slot) :
    step (step (erase slot s)) = s := by
  rcases hs with rfl | rfl | rfl | rfl <;> cases slot <;>
    norm_num [erase, trained, flipX, flipY, step, clip, min_def, max_def]

/-- Events are listed in chronological order, with two ordinary updates between them. -/
noncomputable def runTurnover : List Slot → State → State
  | [], s => s
  | slot :: rest, s => runTurnover rest (step (step (erase slot s)))

theorem arbitrary_turnover_preserves_corner (slots : List Slot) (s : State)
    (hs : Corner s) : runTurnover slots s = s := by
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    simpa [runTurnover, recovers_after_erasure s hs slot] using ih

/-- Erasing two coordinates leaves at most one coordinate available to regenerate the rest. -/
def axis (survivor : Slot) (v : ℝ) : State :=
  match survivor with
  | .activityX => ⟨v, 0, 0⟩
  | .activityY => ⟨0, v, 0⟩
  | .receiver => ⟨0, 0, v⟩

theorem step_axis (survivor : Slot) (v : ℝ) :
    step (axis survivor v) = axis survivor (clip (v / 2)) := by
  cases survivor <;> simp [step, axis, clip]

/-- The remaining coordinate may decay, but the two erased coordinates stay zero forever. -/
theorem double_erasure_cannot_recruit (survivor : Slot) (v : ℝ) (n : ℕ) :
    ∃ a : ℝ, step^[n] (axis survivor v) = axis survivor a := by
  induction n with
  | zero => exact ⟨v, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨clip (a / 2), by rw [Function.iterate_succ_apply', ha, step_axis]⟩

theorem axis_not_corner (survivor : Slot) (v : ℝ) : ¬ Corner (axis survivor v) := by
  cases survivor <;> norm_num [Corner, axis, trained, flipX, flipY, State.mk.injEq]

theorem double_erasure_never_recovers_corner (survivor : Slot) (v : ℝ) (n : ℕ) :
    ¬ Corner (step^[n] (axis survivor v)) := by
  obtain ⟨a, ha⟩ := double_erasure_cannot_recruit survivor v n
  rw [ha]
  exact axis_not_corner survivor a

theorem full_erasure_is_absorbing (n : ℕ) : step^[n] (blank 0 0) = blank 0 0 := by
  have h : step (blank 0 0) = blank 0 0 := by norm_num [blank, step, clip, min_def, max_def]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h]

/-- With the same positive stimulus and neutral initial output, only the retained
receiver varies. Output is read from the next physical state. -/
noncomputable def probe (s : State) : State := ⟨0, 1/8, s.r⟩

theorem common_probe_reads_receiver (s : State) (hs : Corner s) :
    (step (probe s)).x = s.r / 2 := by
  rcases hs with rfl | rfl | rfl | rfl <;>
    norm_num [probe, trained, flipX, flipY, step, clip, min_def, max_def]

theorem common_probe_opposite_responses :
    (step (probe trained)).x = (1 : ℝ)/2 ∧
    (step (probe (flipX trained))).x = -(1 : ℝ)/2 := by
  norm_num [probe, trained, flipX, step, clip, min_def, max_def]

end Unification.ReceiverOnset.Turnover

/-! ## Partition and recovery along a lineage -/

namespace Unification.ReceiverOnset

/-- At the imposed division, the parent keeps its two carrier coordinates and
half the signed receiver amplitude. The new compartment is supplied with the
same unsigned unit excitation for both lineages, zero second carrier, and the
other half of the receiver. This is an allocation rule for one model coordinate;
it does not price compartment production, excitation or subsequent amplification. -/
noncomputable def partitionReceiver (s : State) : State × State :=
  (⟨s.x, s.y, s.r / 2⟩, ⟨1, 0, s.r / 2⟩)

theorem partition_receiver_conserves (s : State) :
    (partitionReceiver s).1.r + (partitionReceiver s).2.r = s.r ∧
    (partitionReceiver s).1.r = (partitionReceiver s).2.r := by
  constructor
  · dsimp [partitionReceiver]; ring
  · rfl

/-- Half a receiver plus the original carriers restores the parent in one step.
A fresh daughter restores the same signed organization in two. No cue is supplied
during these steps. The rate laws and division rule themselves are stipulated. -/
theorem partition_receiver_recovers {s : State} (hs : s = trained ∨ s = flipY trained) :
    step (partitionReceiver s).1 = s ∧
    step (step (partitionReceiver s).2) = s := by
  rcases hs with rfl | rfl <;> constructor <;> apply State.ext <;>
    norm_num [step, partitionReceiver, clip, trained, flipY]

/-- Follow either descendant at each imposed division. Use two applications of
the same free evolution for both compartments between successive divisions. -/
noncomputable def followFissions : List Bool → State → State
  | [], s => s
  | daughter :: rest, s =>
    let pair := partitionReceiver s
    let young := if daughter then pair.2 else pair.1
    followFissions rest (step (step young))

theorem all_fission_lineages_recover (path : List Bool) {s : State}
    (hs : s = trained ∨ s = flipY trained) : followFissions path s = s := by
  have h := partition_receiver_recovers hs
  have fixed : step s = s := hs.elim (fun e => e ▸ trained_fixed)
    (fun e => e ▸ flipY_trained_fixed)
  induction path with
  | nil => rfl
  | cons branch rest ih =>
    cases branch <;> simp [followFissions, h.1, h.2, fixed, ih]

/-- Opposite untrained founder inputs create opposite stable receiver signs.
After acquisition all descendants along every finite choice of branches keep
their founder's sign under the same fission and maturation rules. -/
theorem founder_sign_persists_through_fission (path : List Bool) {x y : ℝ}
    (hx : 3 / 4 ≤ x) (hx' : x ≤ 1) (hy : 3 / 4 ≤ y) (hy' : y ≤ 1) :
    followFissions path (step (step (blank x y))) = trained ∧
    followFissions path (step (step (blank x (-y)))) = flipY trained := by
  rw [acquire_pos hx hx' hy hy', acquire_negY hx hx' hy hy']
  exact ⟨all_fission_lineages_recover path (Or.inl rfl),
    all_fission_lineages_recover path (Or.inr rfl)⟩

/-- The identical fresh compartment deprived of the partitioned receiver remains
on the unsigned excitation axis. Its excitation halves each step, and neither
receiver sign ever forms. -/
theorem unseeded_fission_daughter (n : ℕ) :
    step^[n] (blank 1 0) = blank ((1 / 2 : ℝ) ^ n) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hlo : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) _
    have hhi : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hclip : clip (((1 / 2 : ℝ) ^ n) / 2) = ((1 / 2 : ℝ) ^ n) / 2 :=
      clip_of_mem (by linarith) (by linarith)
    apply State.ext <;> simp [step, blank, pow_succ, clip_of_mem (z := 0)
      (by norm_num) (by norm_num), div_eq_mul_inv] at hclip ⊢
    exact hclip

end Unification.ReceiverOnset

#print axioms Unification.ReceiverOnset.Turnover.arbitrary_turnover_preserves_corner
#print axioms Unification.ReceiverOnset.Turnover.double_erasure_never_recovers_corner
#print axioms Unification.ReceiverOnset.founder_sign_persists_through_fission
#print axioms Unification.ReceiverOnset.unseeded_fission_daughter
