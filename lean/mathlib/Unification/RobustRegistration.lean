import Unification.CollectiveRegistration
import Mathlib.Tactic.Linarith

/-!
# Resolving noisy histories without a prescribed turn threshold

A single unknown subset tone produces an unwrapped phase increment from
a common origin. The reader may use its entire history with bounded uniform
error. Two differently labelled tones can be decoded in the worst case
exactly when their final increments differ by more than twice the error.
This forces a delay even for at least one binary membership question.
-/

namespace Unification.RobustRegistration

open Unification.SlowCombinations
open Unification.CollectiveRegistration

variable {N : ℕ} {R : Type*}

/-- An observed phase increment, in turns, on the available closed interval. -/
abbrev Trace (t : ℝ) := Set.Icc (0 : ℝ) t → ℝ

/-- Closed uniform error balls allow correlated or adversarial errors. -/
def Fits (f : Fin N → ℝ) (t ε : ℝ) (s : Finset (Fin N)) (y : Trace t) : Prop :=
  ∀ z, |y z - z.val * subsetSum f s| ≤ ε

/-- One decoder must answer the requested question for every possible
subset and every allowed observation. It has no other input. -/
def CanRead (f : Fin N → ℝ) (t ε : ℝ) (question : Finset (Fin N) → R) : Prop :=
  ∃ read : Trace t → R, ∀ s y, Fits f t ε s y → read y = question s

/-- If even the final separation is at most `2 * ε`, the pointwise midpoint
is a single history compatible with both inputs over the entire interval. -/
theorem common_history (f : Fin N → ℝ) {t ε : ℝ} (s u : Finset (Fin N))
    (close : t * |subsetSum f s - subsetSum f u| ≤ 2 * ε) :
    ∃ y : Trace t, Fits f t ε s y ∧ Fits f t ε u y := by
  let y : Trace t := fun z => (z.val * subsetSum f s + z.val * subsetSum f u) / 2
  have h (z : Set.Icc (0 : ℝ) t) :
      |z.val * subsetSum f s - z.val * subsetSum f u| ≤ 2 * ε := by
    rw [← mul_sub, abs_mul, abs_of_nonneg z.property.1]
    exact (mul_le_mul_of_nonneg_right z.property.2 (abs_nonneg _)).trans close
  refine ⟨y, ?_, ?_⟩ <;> intro z <;> dsimp only [y] <;>
    obtain ⟨lo, hi⟩ := abs_le.mp (h z) <;> rw [abs_le] <;> constructor <;> linarith

/-- For `t ≥ 0`, a decoder exists iff every pair requiring different answers is
separated by more than `2 * ε`. The reverse implication uses just the endpoint
to rule out ambiguity. -/
theorem canRead_iff (f : Fin N → ℝ) {t ε : ℝ} (ht : 0 ≤ t)
    (question : Finset (Fin N) → R) :
    CanRead f t ε question ↔ ∀ s u, question s ≠ question u →
      2 * ε < t * |subsetSum f s - subsetSum f u| := by
  classical
  constructor
  · rintro ⟨read, correct⟩ s u ne
    by_contra! close
    obtain ⟨y, hs, hu⟩ := common_history f s u close
    exact ne ((correct s y hs).symm.trans (correct u y hu))
  · intro sep
    let endpt : Set.Icc (0 : ℝ) t := ⟨t, ht, le_rfl⟩
    let ok (y : Trace t) (s : Finset (Fin N)) := |y endpt - t * subsetSum f s| ≤ ε
    refine ⟨fun y => if h : ∃ u, ok y u then question (Classical.choose h)
      else question ∅, ?_⟩
    intro s y hs
    have hx : ∃ u, ok y u := ⟨s, hs endpt⟩
    simp only [dite_eq_left hx]
    by_contra ne
    apply (sep _ _ ne).not_ge
    have ha : |y endpt - t * subsetSum f (Classical.choose hx)| ≤ ε :=
      Classical.choose_spec hx
    have hb : |y endpt - t * subsetSum f s| ≤ ε := hs endpt
    rw [← abs_of_nonneg ht, ← abs_mul, mul_sub, abs_le]
    obtain ⟨a, b⟩ := abs_le.mp ha
    obtain ⟨c, d⟩ := abs_le.mp hb
    constructor <;> linarith

/-- Even an arbitrary postprocessing of the entire trace must pay for
the number of distinct answers, irrespective of how those answers are encoded. -/
theorem answer_budget {m : ℕ} (hm : 2 ≤ m) {F t ε : ℝ} (ht : 0 ≤ t)
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F)
    (question : Finset (Fin N) → R) (labels : Fin m → Finset (Fin N))
    (distinct : Function.Injective (question ∘ labels)) (ok : CanRead f t ε question) :
    2 * ε * ((m : ℝ) - 1) ≤ t * (N * F) :=
  resolution_budget hm ht f hf labels fun _ _ ne =>
    ((canRead_iff f ht question).mp ok _ _ (distinct.ne ne)).le

/-- For `N > 0`, at least one channel's presence is expensive to decide. The same
channel works for every horizon `t ≥ 0`, error bound, and decoder. -/
theorem hard_bit (hN : 0 < N) {F : ℝ} (f : Fin N → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) :
    ∃ i : Fin N, ∀ t ε : ℝ, 0 ≤ t →
      CanRead f t ε (fun s => decide (i ∈ s)) →
        2 * ε * ((2 : ℝ) ^ N - 1) < t * (N * F) := by
  obtain ⟨s, u, ne, gap⟩ := exists_close_subset_sums hN f hf
  have diff : ∃ i, decide (i ∈ s) ≠ decide (i ∈ u) := by
    by_contra! h
    apply ne
    ext i
    simpa using (congrArg (fun b : Bool => b = true) (h i))
  obtain ⟨i, hi⟩ := diff
  refine ⟨i, fun t ε ht ok => ?_⟩
  have pos : 0 < (2 : ℝ) ^ N - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) hN.ne')
  have lt := ((canRead_iff f ht _).mp ok s u hi).trans_le
    (mul_le_mul_of_nonneg_left gap ht)
  rwa [← mul_div_assoc, lt_div_iff₀ pos] at lt

/-- If `m > 0` distinct individual membership questions can each be answered
reliably at the same horizon `t ≥ 0`, restricting to those `m` channels gives
`2 * ε * (2 ^ m - 1) < t * (m * F)`. The readers need not share an implementation. -/
theorem readable_channels {m : ℕ} (hm : 0 < m) {F t ε : ℝ} (ht : 0 ≤ t)
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F)
    (e : Fin m ↪ Fin N)
    (readable : ∀ i : Fin m, CanRead f t ε (fun s => decide (e i ∈ s))) :
    2 * ε * ((2 : ℝ) ^ m - 1) < t * (m * F) := by
  obtain ⟨i, h⟩ := hard_bit hm (fun j => f (e j)) (fun j => hf (e j))
  apply h t ε ht
  apply (canRead_iff _ ht _).mpr
  intro s u diff
  have ne : decide (e i ∈ s.map e) ≠ decide (e i ∈ u.map e) := by
    simpa using diff
  have gap := (canRead_iff f ht _).mp (readable i) (s.map e) (u.map e) ne
  simpa only [subsetSum, Finset.sum_map] using gap

/-- For distinct scaled log-prime rates and any fixed finite error `ε ≥ 0`,
every question eventually has a reliable decoder. -/
theorem prime_recovery (hN : 0 < N) (p : Fin N → ℕ) (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ < t →
      ∀ question : Finset (Fin N) → R, CanRead (fun i => c * Real.log (p i)) t ε question := by
  let f : Fin N → ℝ := fun i => c * Real.log (p i)
  obtain ⟨T, pos, rule⟩ := first_write hN f (prime_labels p hp inj hc)
  have h0 : 0 ≤ 2 * ε * T := mul_nonneg (by positivity) pos.le
  refine ⟨2 * ε * T, h0, fun t ht question => ?_⟩
  have ht0 := h0.trans ht.le
  have ready := (rule t (t / T) ht0).mpr (le_of_eq (div_mul_cancel₀ t pos.ne'))
  apply (canRead_iff f ht0 question).mpr
  intro s u hsu
  exact ((lt_div_iff₀ pos).mpr ht).trans_le (ready s u (fun h => hsu (congrArg question h)))

/-- Any fixed processing of the trace, for example wrapping phase or
retaining only discrete samples, is already covered by the lower bounds.
This implication does not carry over the sufficient recovery condition. -/
theorem via_sensor {Y : Type*} (f : Fin N → ℝ) {t ε : ℝ}
    (question : Finset (Fin N) → R) (sensor : Trace t → Y) (read : Y → R)
    (correct : ∀ s y, Fits f t ε s y → read (sensor y) = question s) :
    CanRead f t ε question :=
  ⟨read ∘ sensor, correct⟩

/-- With rates in `[0, 1]`, one time unit, and error `1 / 100` turn, no nine
channels can each have a reliable membership decoder on all subsets.
This is an upper bound, with no claim that eight are attainable. -/
theorem no_nine (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (e : Fin 9 ↪ Fin N) :
    ¬ ∀ i : Fin 9, CanRead f 1 (1 / 100) (fun s => decide (e i ∈ s)) := by
  intro all
  have bound := readable_channels (by decide : 0 < 9) zero_le_one f hf e all
  norm_num at bound

#print axioms common_history
#print axioms canRead_iff
#print axioms answer_budget
#print axioms hard_bit
#print axioms readable_channels
#print axioms prime_recovery
#print axioms via_sensor
#print axioms no_nine

end Unification.RobustRegistration
