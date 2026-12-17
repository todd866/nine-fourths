import Unification.FoldEntrain

/-! A fixed rule listens before the challenge is known. Each sample
removes incompatible candidates. Binary actions permit a sharp test
of the resulting population against every bounded disturbance. -/

namespace FoldListening

variable {X J H : Type*}

/-- The error budget is per reading. Correlated errors are allowed. -/
def possible (signal : X → J → ℝ) (r : ℝ) (w : J → ℝ) : Set X :=
  {x | ∀ j, |signal x j - w j| ≤ r}

/-- The two closed error boxes touch at equality. Their common
record can be constructed without choosing any challenge. -/
theorem overlap (signal : X → J → ℝ) (r : ℝ) (x z : X) :
    (∃ w, x ∈ possible signal r w ∧ z ∈ possible signal r w) ↔
    ∀ j, |signal x j - signal z j| ≤ 2*r := by
  constructor
  · rintro ⟨w, hx, hz⟩ j
    have a := abs_le.mp (hx j)
    have b := abs_le.mp (hz j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro near
    refine ⟨fun j => (signal x j + signal z j)/2, ?_, ?_⟩
    · intro j
      have a := abs_le.mp (near j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro j
      have a := abs_le.mp (near j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An incoming pair consists of a column of reference values and
one live reading. A candidate once removed cannot return. -/
def step (r : ℝ) (s : Set X) (p : (X → ℝ) × ℝ) : Set X :=
  {x | x ∈ s ∧ |p.1 x - p.2| ≤ r}

/-- The active candidates suffice. No replay of the trace or
knowledge of the later challenge is needed. -/
theorem streaming (f : X → ℕ → ℝ) (w : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    FoldEntrain.listen (step r) (fun j => (fun x => f x j, w j)) Set.univ n =
      possible (fun x (j : Fin n) => f x j.val) r (fun j => w j.val) := by
  ext x
  have keep (t : ℕ) :
      x ∈ FoldEntrain.listen (step r) (fun j => (fun z => f z j, w j)) Set.univ t ↔
        ∀ j < t, |f x j - w j| ≤ r := by
    induction t with
    | zero => simp [FoldEntrain.listen]
    | succ t ih =>
      rw [FoldEntrain.listen]
      change (_ ∧ |f x t - w t| ≤ r) ↔ _
      rw [ih]
      constructor
      · rintro ⟨before, last⟩ j hj
        by_cases h : j = t
        · exact h.symm ▸ last
        · exact before j (by omega)
      · intro h
        exact ⟨fun j hj => h j (by omega), h t (by omega)⟩
  rw [keep]
  exact ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩

/-- The gain is the benefit of true over false. For a nonnegative
tolerance e this tests whether the loss against the better action
is at most e. -/
def acceptable (e gain : ℝ) (a : Bool) : Prop :=
  if a then -gain ≤ e else gain ≤ e

/-- A candidate can insist on true only when false costs too much. -/
noncomputable def plan (gain : X → H → ℝ) (e : ℝ) (s : Set X) (h : H) : Bool := by
  classical
  exact decide (∃ x ∈ s, e < gain x h)

/-- Opposed requirements must separate somewhere in the trace.
When they do, the same population of survivors answers every h. -/
theorem sufficient {signal : X → J → ℝ} {gain : X → H → ℝ} {r e : ℝ}
    (sep : ∀ x z h, e < gain x h → gain z h < -e →
      ∃ j, 2*r < |signal x j - signal z j|)
    (w : J → ℝ) (x : X) (h : H) (hx : x ∈ possible signal r w) :
    acceptable e (gain x h) (plan gain e (possible signal r w) h) := by
  classical
  by_cases insist : ∃ z ∈ possible signal r w, e < gain z h
  · simp only [plan, decide_eq_true insist, acceptable, if_true]
    obtain ⟨z, hz, needs⟩ := insist
    by_contra bad
    obtain ⟨j, apart⟩ := sep z x h needs (by linarith)
    exact (not_lt_of_ge ((overlap signal r z x).mp ⟨w, hz, hx⟩ j)) apart
  · have small : gain x h ≤ e := le_of_not_gt fun hgt => insist ⟨x, hx, hgt⟩
    simpa [plan, insist, acceptable] using small

/-- Even an unrestricted deterministic reader of the full noisy
trace cannot improve on the attainable worst loss of the gate. -/
theorem threshold (signal : X → J → ℝ) (gain : X → H → ℝ) (r e : ℝ) :
    (∃ act : (J → ℝ) → H → Bool, ∀ w x h, x ∈ possible signal r w →
      acceptable e (gain x h) (act w h)) ↔
    ∀ x z h, e < gain x h → gain z h < -e →
      ∃ j, 2*r < |signal x j - signal z j| := by
  constructor
  · rintro ⟨act, works⟩ x z h hi lo
    by_contra! close
    obtain ⟨w, hx, hz⟩ := (overlap signal r x z).mpr close
    have a := works w x h hx
    have b := works w z h hz
    cases choice : act w h <;> simp [acceptable, choice] at a b <;> linarith
  · intro sep
    exact ⟨fun w => plan gain e (possible signal r w), sufficient sep⟩

end FoldListening
