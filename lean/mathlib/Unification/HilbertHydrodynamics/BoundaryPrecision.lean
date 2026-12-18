import Unification.HilbertHydrodynamics.HarmonicCascade
import Unification.HilbertHydrodynamics.BoundaryFront
import Unification.HilbertHydrodynamics.BoundaryCone

/-!
# A fixed detection floor can hide one full unit of energy forever

Keep the fundamental at one and place another unit farther up the ladder.
By the time the second pulse can influence the record, the fundamental
has already fallen below the detection floor and stays there.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology

theorem same_prefix {x y : Ladder} {k : ℕ} (h : ∀ j, j ≤ k → x j = y j) :
    RecordEq x y k := by
  induction k generalizing x y with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    change (x 0).1 ^ 2 = (y 0).1 ^ 2
    rw [h 0 le_rfl]
  | succ k ih =>
    have step_eq (j : ℕ) (hj : j ≤ k) : cycle x j = cycle y j := by
      apply Prod.ext (next_even (fun i hi => h i (by omega)))
      change lower (upper (x j).1 (x j).2) (lower (x (j+1)).1 (x (j+1)).2) =
        lower (upper (y j).1 (y j).2) (lower (y (j+1)).1 (y (j+1)).2)
      rw [h j (by omega), h (j+1) (by omega)]
    intro n hn
    cases n with
    | zero =>
      change (x 0).1 ^ 2 = (y 0).1 ^ 2
      rw [h 0 (Nat.zero_le _)]
    | succ n =>
      rw [read_next x n, read_next y n]
      exact ih step_eq n (by omega)

def twoPulse (r : ℕ) : Ladder :=
  fun j => (if j = 0 then 1 else 0, if j = r then 1 else 0)

def detected (ε : ℝ) (x : Ladder) (n : ℕ) :=
  if readEnergy x n < ε then (0 : ℝ) else readEnergy x n

theorem two_ready (r : ℕ) : Energy (twoPulse r) 2 ∧ Aligned (twoPulse r) ∧
    (twoPulse r 0).1 = 1 := by
  refine ⟨?_, ?_, by simp [twoPulse]⟩
  · have e : cell (twoPulse r) = fun j => (if j = 0 then 1 else 0 : ℝ) +
        (if j = r then 1 else 0 : ℝ) := by
      funext j
      simp [cell, twoPulse, ite_pow]
    rw [Energy, e, show (2:ℝ) = 1 + 1 by norm_num]
    exact (hasSum_ite_eq 0 (1:ℝ)).add (hasSum_ite_eq r (1:ℝ))
  · intro j
    unfold twoPulse
    dsimp
    constructor <;> split <;> norm_num

theorem before_arrival {k r : ℕ} (h : k < r) : RecordEq (twoPulse r) seed k := by
  apply same_prefix
  intro j hj
  by_cases hz : j = 0
  · subst j
    simp [twoPulse, seed, show 0 ≠ r by omega]
  · simp [twoPulse, seed, hz, show j ≠ r by omega]

theorem read_as_cut (x : Ladder) (n : ℕ) : readEnergy x n = middle (run x n) 0 := by
  simp [middle, before, readEnergy, aAt]

theorem read_falls {x : Ladder} {E : ℝ} (he : Energy x E) (ha : Aligned x) :
    Antitone (readEnergy x) ∧ Tendsto (readEnergy x) atTop (𝓝 0) := by
  rw [funext (read_as_cut x)]
  exact ⟨(low_visits he ha 0).1, middle_limit he ha 0⟩

theorem floor_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ r, k < r → ∀ n, detected ε (twoPulse r) n = detected ε seed n ∧
      |readEnergy (twoPulse r) n - readEnergy seed n| < ε := by
  obtain ⟨hs, ht⟩ := read_falls seed_ready.1 seed_ready.2
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hε).exists
  refine ⟨k, fun r hr n => ?_⟩
  have eq := before_arrival hr
  by_cases hn : n ≤ k
  · simp [detected, eq n hn, hε]
  · have h₁ := (read_falls (two_ready r).1 (two_ready r).2.1).1 (lt_of_not_ge hn).le
    have h₂ := hs (lt_of_not_ge hn).le
    rw [eq k le_rfl] at h₁
    have hx : readEnergy (twoPulse r) n < ε := h₁.trans_lt hk
    have hy : readEnergy seed n < ε := h₂.trans_lt hk
    constructor
    · simp [detected, hx, hy]
    · have hx0 : 0 ≤ readEnergy (twoPulse r) n := sq_nonneg _
      have hy0 : 0 ≤ readEnergy seed n := sq_nonneg _
      rw [abs_lt]
      constructor <;> linarith only [hx, hy, hx0, hy0]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.same_prefix
#print axioms HilbertSpine.Harmonic.two_ready
#print axioms HilbertSpine.Harmonic.before_arrival
#print axioms HilbertSpine.Harmonic.read_as_cut
#print axioms HilbertSpine.Harmonic.read_falls
#print axioms HilbertSpine.Harmonic.floor_tail
