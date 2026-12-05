import Unification.PulseDynamics

/-!
# When a finite observation window becomes a predictive state

Equal windows determine the next observation exactly when extending the window
stops refining its collision partition. At that point the window determines
the entire future history. For a nonempty window this is also exactly forward
invariance of its collision partition.

The predictor is defined on attained windows, so no arbitrary default record
or inhabitedness assumption is required. A fixed number of field-valued or
real-valued observations is not a fixed number of bits of memory.
-/

namespace Unification.FinitePrediction

open PulseDynamics

variable {S R : Type*}

/-- The first `k` observations, including the observation at time zero. -/
def prefixHistory (step : S → S) (observe : S → R) (k : ℕ) (x : S) : Fin k → R :=
  fun t => history step observe x t.val

/-- States collide when their first `k` observations agree. -/
def prefixCode (step : S → S) (observe : S → R) (k : ℕ) : Setoid S :=
  Setoid.ker (prefixHistory step observe k)

/-- A length-`k` observation window determines the next observation. -/
def NextDetermined (step : S → S) (observe : S → R) (k : ℕ) : Prop :=
  ∀ x y, prefixHistory step observe k x = prefixHistory step observe k y →
    history step observe x k = history step observe y k

theorem prefixCode_antitone (step : S → S) (observe : S → R) {k l : ℕ}
    (hkl : k ≤ l) : prefixCode step observe l ≤ prefixCode step observe k := by
  intro x y h
  funext t
  exact congrFun h ⟨t.val, lt_of_lt_of_le t.isLt hkl⟩

theorem historyCode_le_prefixCode (step : S → S) (observe : S → R) (k : ℕ) :
    historyCode step observe ≤ prefixCode step observe k := by
  intro x y h
  funext t
  exact congrFun h t.val

theorem prefixCode_succ_iff (step : S → S) (observe : S → R)
    (k : ℕ) (x y : S) :
    prefixCode step observe (k + 1) x y ↔
      prefixCode step observe k x y ∧
        history step observe x k = history step observe y k := by
  constructor
  · intro h
    exact ⟨prefixCode_antitone step observe (Nat.le_succ k) h,
      congrFun h ⟨k, Nat.lt_succ_self k⟩⟩
  · rintro ⟨h, hn⟩
    funext t
    by_cases ht : t.val < k
    · exact congrFun h ⟨t.val, ht⟩
    · have he : t.val = k := by omega
      simpa only [prefixHistory, he] using hn

/-- A next-record rule exists exactly when one more observation makes no new
distinctions between states. This includes the zero-length window. -/
theorem nextDetermined_iff_partition_stops (step : S → S) (observe : S → R) (k : ℕ) :
    NextDetermined step observe k ↔
      prefixCode step observe k = prefixCode step observe (k + 1) := by
  constructor
  · intro h
    apply le_antisymm
    · intro x y hxy
      exact (prefixCode_succ_iff step observe k x y).mpr ⟨hxy, h x y hxy⟩
    · exact prefixCode_antitone step observe (Nat.le_succ k)
  · intro h x y hxy
    have he : prefixCode step observe (k + 1) x y := h ▸ hxy
    exact ((prefixCode_succ_iff step observe k x y).mp he).2

theorem nextDetermined_forwardInvariant (step : S → S) (observe : S → R)
    (k : ℕ) (h : NextDetermined step observe k) :
    ForwardInvariant (prefixCode step observe k) step := by
  intro x y hxy
  funext t
  change history step observe (step x) t.val = history step observe (step y) t.val
  simp only [history_step]
  by_cases ht : t.val + 1 < k
  · exact congrFun hxy ⟨t.val + 1, ht⟩
  · have he : t.val + 1 = k := by omega
    rw [he]
    exact h x y hxy

/-- Positive window length supplies the current observation as well as a
forward-invariant partition. The positivity condition cannot be dropped. -/
theorem nextDetermined_iff_forwardInvariant (step : S → S) (observe : S → R)
    {k : ℕ} (hk : 0 < k) :
    NextDetermined step observe k ↔ ForwardInvariant (prefixCode step observe k) step := by
  constructor
  · exact nextDetermined_forwardInvariant step observe k
  · intro h x y hxy
    cases k with
    | zero => omega
    | succ k =>
      have he := congrFun (h hxy) ⟨k, Nat.lt_succ_self k⟩
      simpa only [prefixHistory, history_step] using he

/-- Predicting one further observation uniformly over all states is enough to
predict the entire future. The resulting partition is the predictive quotient. -/
theorem nextDetermined_iff_historyCode (step : S → S) (observe : S → R) (k : ℕ) :
    NextDetermined step observe k ↔
      prefixCode step observe k = historyCode step observe := by
  constructor
  · intro h
    apply le_antisymm
    · apply historyCode_greatest step observe (prefixCode step observe k)
      · intro x y hxy
        cases k with
        | zero => exact h x y hxy
        | succ k => exact congrFun hxy ⟨0, Nat.zero_lt_succ k⟩
      · exact nextDetermined_forwardInvariant step observe k h
    · exact historyCode_le_prefixCode step observe k
  · intro h x y hxy
    have he : historyCode step observe x y := h ▸ hxy
    exact congrFun he k

/-- Every longer window remains predictive after the first closure. -/
theorem nextDetermined_mono (step : S → S) (observe : S → R) {k l : ℕ}
    (hkl : k ≤ l) (h : NextDetermined step observe k) :
    NextDetermined step observe l := by
  intro x y hxy
  have he := prefixCode_antitone step observe hkl hxy
  have hh : historyCode step observe x y :=
    (nextDetermined_iff_historyCode step observe k).mp h ▸ he
  exact congrFun hh l

theorem prefixCode_stabilizes (step : S → S) (observe : S → R) {k l : ℕ}
    (hkl : k ≤ l) (h : NextDetermined step observe k) :
    prefixCode step observe l = historyCode step observe :=
  (nextDetermined_iff_historyCode step observe l).mp
    (nextDetermined_mono step observe hkl h)

/-- Only windows produced by actual states are used as predictor inputs. -/
def AttainedWindow (step : S → S) (observe : S → R) (k : ℕ) :=
  Set.range (prefixHistory step observe k)

noncomputable def predictNext (step : S → S) (observe : S → R) (k : ℕ)
    (z : AttainedWindow step observe k) : R :=
  history step observe (Classical.choose z.property) k

theorem predictNext_prefix (step : S → S) (observe : S → R) (k : ℕ)
    (h : NextDetermined step observe k) (x : S) :
    predictNext step observe k ⟨prefixHistory step observe k x, x, rfl⟩ =
      history step observe x k := by
  apply h
  exact Classical.choose_spec (show ∃ y,
    prefixHistory step observe k y = prefixHistory step observe k x from ⟨x, rfl⟩)

/-- The logical criterion is equivalent to an actual predictor on attained
windows, including empty state and observation carriers. -/
theorem exists_predictor_iff (step : S → S) (observe : S → R) (k : ℕ) :
    (∃ predict : AttainedWindow step observe k → R,
      ∀ x, predict ⟨prefixHistory step observe k x, x, rfl⟩ =
        history step observe x k) ↔ NextDetermined step observe k := by
  constructor
  · rintro ⟨predict, hpredict⟩ x y hxy
    rw [← hpredict x, ← hpredict y]
    congr 1
    exact Subtype.ext hxy
  · intro h
    exact ⟨predictNext step observe k, predictNext_prefix step observe k h⟩

/-- A representative formula for the autonomous update of an attained window. -/
noncomputable def windowStep (step : S → S) (observe : S → R) (k : ℕ)
    (z : AttainedWindow step observe k) : AttainedWindow step observe k :=
  ⟨prefixHistory step observe k (step (Classical.choose z.property)),
    step (Classical.choose z.property), rfl⟩

theorem windowStep_prefix (step : S → S) (observe : S → R) (k : ℕ)
    (h : NextDetermined step observe k) (x : S) :
    windowStep step observe k ⟨prefixHistory step observe k x, x, rfl⟩ =
      ⟨prefixHistory step observe k (step x), step x, rfl⟩ := by
  apply Subtype.ext
  apply nextDetermined_forwardInvariant step observe k h
  exact Classical.choose_spec (show ∃ y,
    prefixHistory step observe k y = prefixHistory step observe k x from ⟨x, rfl⟩)

theorem zero_prefix_forwardInvariant (step : S → S) (observe : S → R) :
    ForwardInvariant (prefixCode step observe 0) step := by
  intro x y _
  funext t
  exact Fin.elim0 t

/-- Forward invariance of an empty window alone supplies no record prediction. -/
theorem zero_window_need_not_predict :
    ¬ NextDetermined (id : Bool → Bool) id 0 := by
  intro h
  have he := h false true (by funext t; exact Fin.elim0 t)
  cases he

#print axioms prefixCode_antitone
#print axioms nextDetermined_iff_partition_stops
#print axioms nextDetermined_iff_forwardInvariant
#print axioms nextDetermined_iff_historyCode
#print axioms prefixCode_stabilizes
#print axioms exists_predictor_iff
#print axioms windowStep_prefix
#print axioms zero_window_need_not_predict

end Unification.FinitePrediction
