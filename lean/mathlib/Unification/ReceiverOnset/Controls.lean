import Unification.ReceiverOnset.Model
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr

/-!
# Formation, retention and matched probe histories
-/

/-! ## Decay and removal of feedback -/

namespace Unification.ReceiverOnset

/-- The whole model can remain in the cube of radius `m` when `m` is small. -/
def inAmplitudeCube (s : State) (m : ℝ) : Prop :=
  |s.x| ≤ m ∧ |s.y| ≤ m ∧ |s.r| ≤ m

private theorem control_clip_abs_le (z : ℝ) : |clip z| ≤ |z| := by
  unfold clip
  rcases le_total 1 z with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), abs_of_nonneg (by linarith)]
    exact h
  · rw [min_eq_right h]
    rcases le_total (-1) z with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
        abs_of_nonpos (by linarith)]
      linarith

private theorem control_coordinate_bound {a b c m : ℝ} (hm : 0 ≤ m) (hsmall : m ≤ 1/16)
    (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) :
    |clip (a / 2 + 4*b*c)| ≤ (3/4)*m := by
  calc
    _ ≤ |a / 2 + 4*b*c| := control_clip_abs_le _
    _ ≤ |a / 2| + |4*b*c| := abs_add_le _ _
    _ = |a| / 2 + 4 * |b| * |c| := by rw [abs_div, abs_mul, abs_mul]; norm_num
    _ ≤ m/2 + 4*m*m := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hm (sub_nonneg.mpr hsmall)]

/-- On the small-amplitude cube every full-loop step contracts the common bound. -/
theorem small_amplitude_step {s : State} {m : ℝ} (hm : 0 ≤ m) (hsmall : m ≤ 1/16)
    (h : inAmplitudeCube s m) : inAmplitudeCube (step s) ((3/4)*m) :=
  ⟨control_coordinate_bound hm hsmall h.1 h.2.1 h.2.2,
   control_coordinate_bound hm hsmall h.2.1 h.1 h.2.2,
   control_coordinate_bound hm hsmall h.2.2 h.1 h.2.1⟩

/-- In a full neighbourhood of zero the three model coordinates decay geometrically. -/
theorem small_amplitude_geometric_decay {s : State} {m : ℝ} (hm : 0 ≤ m)
    (hsmall : m ≤ 1/16) (h : inAmplitudeCube s m) (n : ℕ) :
    inAmplitudeCube (step^[n] s) ((3/4 : ℝ)^n*m) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hpow : (3/4 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmn : (3/4 : ℝ)^n*m ≤ 1/16 := by nlinarith [mul_le_mul_of_nonneg_right hpow hm]
    rw [Function.iterate_succ_apply', pow_succ]
    convert small_amplitude_step (by positivity) hmn ih using 1; ring

/-- Only the return path is cut. Formation of the receiver from `x*y` remains active. -/
noncomputable def noReceiverReturn (s : State) : State :=
  ⟨clip (s.x/2), clip (s.y/2), clip (s.r/2 + 4*s.x*s.y)⟩

/-- Return-path ablation exactly preserves the first receiver response. -/
theorem no_return_preserves_receiver_update (s : State) :
    (noReceiverReturn s).r = (step s).r := rfl

/-- Even without the return path, the receiver forms at full amplitude on this blank start. -/
theorem no_return_initial_formation : (noReceiverReturn (blank 1 1)).r = 1 := by
  norm_num [noReceiverReturn, blank, clip]

private theorem control_half_clip (a : ℝ) : |clip (a/2)| ≤ |a|/2 := by
  simpa [abs_div] using control_clip_abs_le (a/2)

private theorem control_no_return_bounds {s : State}
    (hx : |s.x| ≤ 1) (hy : |s.y| ≤ 1) (hr : |s.r| ≤ 16) (n : ℕ) :
    |(noReceiverReturn^[n] s).x| ≤ (3/4 : ℝ)^n ∧
    |(noReceiverReturn^[n] s).y| ≤ (3/4 : ℝ)^n ∧
    |(noReceiverReturn^[n] s).r| ≤ 16*(3/4 : ℝ)^n := by
  induction n with
  | zero => simpa using And.intro hx (And.intro hy hr)
  | succ n ih =>
    let u := noReceiverReturn^[n] s
    have hp : 0 ≤ (3/4 : ℝ)^n := by positivity
    have hpow : (3/4 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨hx', hy', hr'⟩ := ih
    change |u.x| ≤ _ at hx'
    change |u.y| ≤ _ at hy'
    change |u.r| ≤ _ at hr'
    rw [Function.iterate_succ_apply', pow_succ]
    change |clip (u.x/2)| ≤ _ ∧ |clip (u.y/2)| ≤ _ ∧ |clip (u.r/2+4*u.x*u.y)| ≤ _
    refine ⟨?_, ?_, ?_⟩
    · linarith [control_half_clip u.x]
    · linarith [control_half_clip u.y]
    · have hprod : |u.x| * |u.y| ≤ (3/4 : ℝ)^n := by
        calc
          _ ≤ |u.x| * 1 := mul_le_mul_of_nonneg_left (le_trans hy' hpow) (abs_nonneg _)
          _ ≤ _ := by simpa using hx'
      calc
        _ ≤ |u.r/2 + 4*u.x*u.y| := control_clip_abs_le _
        _ ≤ |u.r/2| + |4*u.x*u.y| := abs_add_le _ _
        _ = |u.r|/2 + 4 * (|u.x| * |u.y|) := by
          rw [abs_div, abs_mul, abs_mul]; norm_num; ring
        _ ≤ _ := by linarith

/-- Blocking only the return path makes the receiver decay back to zero, even after formation. -/
theorem no_return_receiver_tends_to_zero {s : State}
    (hx : |s.x| ≤ 1) (hy : |s.y| ≤ 1) (hr : |s.r| ≤ 16) :
    Filter.Tendsto (fun n : ℕ => (noReceiverReturn^[n] s).r) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) (fun n => (control_no_return_bounds hx hy hr n).2.2)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (3/4 : ℝ)) (by norm_num : (3/4 : ℝ) < 1)).const_mul 16

end Unification.ReceiverOnset

/-! ## A neutral interval and a common cue -/

namespace Unification.ReceiverOnset

/-- Each exposure sets the two external coordinates for one update. The receiver
is carried from the preceding state. Free evolution still uses `step` alone. -/
abbrev Exposure := ℝ × ℝ

noncomputable def expose (s : State) (e : Exposure) : State := step ⟨e.1, e.2, s.r⟩

def aligned : List Exposure := [(1, 1), (-1, -1)]
def opposed : List Exposure := [(1, -1), (-1, 1)]

/-- Each port sees one positive and one negative exposure of unit magnitude.
Only their alignment differs. -/
theorem matched_exposures :
    aligned.map Prod.fst = opposed.map Prod.fst ∧
    (aligned.map Prod.snd).Perm (opposed.map Prod.snd) ∧
    aligned.map (fun e => (|e.1|, |e.2|)) = opposed.map (fun e => (|e.1|, |e.2|)) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact List.Perm.swap _ _ []
  · norm_num [aligned, opposed]

/-- After the two exposures, both histories receive the same blank exposure.
Both external coordinates are then zero, and only the receiver distinguishes them. -/
theorem matched_histories_neutral_delay :
    expose (aligned.foldl expose (blank 0 0)) (0, 0) = ⟨0, 0, 1 / 2⟩ ∧
    expose (opposed.foldl expose (blank 0 0)) (0, 0) = ⟨0, 0, -1 / 2⟩ := by
  constructor <;> apply State.ext <;> norm_num [aligned, opposed, expose, blank, step, clip]

/-- A common one-sided cue reads the stored sign at the other port.
One further free step fixes opposite receivers in the corresponding stable states. -/
theorem common_cue_reads_stored_alignment :
    let cue := fun hist : List Exposure =>
      expose (expose (hist.foldl expose (blank 0 0)) (0, 0)) (1, 0)
    (cue aligned).y = 1 ∧ (cue opposed).y = -1 ∧
    step (cue aligned) = trained ∧ step (cue opposed) = flipY trained := by
  dsimp only
  rw [matched_histories_neutral_delay.1, matched_histories_neutral_delay.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [expose, step, clip]
  · norm_num [expose, step, clip]
  · apply State.ext <;> norm_num [expose, step, clip, trained]
  · apply State.ext <;> norm_num [expose, step, clip, flipY, trained]

end Unification.ReceiverOnset

/-! ## Counterbalancing both input streams -/

namespace Unification.ReceiverOnset

/-- Reverse the signs of both drive channels at every exposure. -/
def reverseDrive (h : List Exposure) : List Exposure :=
  h.map (fun e => (-e.1, -e.2))

def alignedClass : List (List Exposure) := [aligned, reverseDrive aligned]
def opposedClass : List (List Exposure) := [opposed, reverseDrive opposed]

/-- Record the entire ordered trace of one channel on each history in a class. -/
def channelTraces (channel : Exposure → ℝ) (histories : List (List Exposure)) :
    List (List ℝ) := histories.map (fun h => h.map channel)

/-- Each class has exactly the same multiset of ordered histories at either
individual port. Only observing the two ports together distinguishes the classes. -/
theorem complete_single_channel_traces_match :
    (channelTraces Prod.fst alignedClass).Perm (channelTraces Prod.fst opposedClass) ∧
    (channelTraces Prod.snd alignedClass).Perm (channelTraces Prod.snd opposedClass) := by
  constructor
  · rfl
  · simpa [alignedClass, opposedClass, reverseDrive, channelTraces, aligned, opposed]
      using (List.Perm.swap ([-1, 1] : List ℝ) ([1, -1] : List ℝ) [])

/-- Probe both classes after the same neutral exposure, using the same one-sided cue. -/
noncomputable def readAfterDelay (h : List Exposure) : ℝ :=
  (expose (expose (h.foldl expose (blank 0 0)) (0, 0)) (1, 0)).y

theorem probe_separates_counterbalanced_classes :
    alignedClass.map readAfterDelay = [1, 1] ∧ opposedClass.map readAfterDelay = [-1, -1] := by
  norm_num [alignedClass, opposedClass, reverseDrive, aligned, opposed, readAfterDelay,
    expose, blank, step, clip]

end Unification.ReceiverOnset

#print axioms Unification.ReceiverOnset.small_amplitude_geometric_decay
#print axioms Unification.ReceiverOnset.no_return_receiver_tends_to_zero
#print axioms Unification.ReceiverOnset.complete_single_channel_traces_match
#print axioms Unification.ReceiverOnset.probe_separates_counterbalanced_classes
