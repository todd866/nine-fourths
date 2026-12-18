import Unification.HilbertHydrodynamics.BoundaryTrace

/-!
# First detection of an upper-mode perturbation

A difference at mode 2k+1 has a first possible arrival at tick k+1.
Positive amplitudes at the even sites of the reference ensure that the
signal survives every intervening pair. There is no sign assumption
on the alternative initial state.
-/

noncomputable section
namespace HilbertSpine.Harmonic

theorem read_next (x : Ladder) (n : ℕ) :
    readEnergy x (n+1) = readEnergy (cycle x) n := by
  unfold readEnergy aAt run
  rw [Function.iterate_succ_apply]

theorem lower_separates {a b c : ℝ} (ha : 0 < a) (hne : b ≠ c) :
    lower a b ≠ lower a c := by
  intro he
  exact hne (infer_gate ha.ne' rfl (congrArg (fun z : ℝ => z^2) he)).1

theorem next_even {x y : Ladder} {j : ℕ} (h : ∀ i, i ≤ j → x i = y i) :
    (cycle x j).1 = (cycle y j).1 := by
  cases j with
  | zero =>
    change lower (x 0).1 (x 0).2 = lower (y 0).1 (y 0).2
    rw [h 0 le_rfl]
  | succ j =>
    change upper (upper (x j).1 (x j).2) (lower (x (j+1)).1 (x (j+1)).2) =
      upper (upper (y j).1 (y j).2) (lower (y (j+1)).1 (y (j+1)).2)
    rw [h j (by omega), h (j+1) le_rfl]

theorem next_positive {x : Ladder} {k : ℕ} (ha : Aligned x)
    (hp : ∀ j, j ≤ k → 0 < (x j).1) (j : ℕ) (hj : j ≤ k) :
    0 < (cycle x j).1 := by
  cases j with
  | zero => exact div_pos (hp 0 hj) (denom_pos _ _)
  | succ j =>
    exact upper_pos (upper_pos (hp j (by omega)) (ha j).2)
      (aligned_inside ha (j+1)).1

theorem first_difference {x y : Ladder} {k : ℕ} (ha : Aligned x)
    (hp : ∀ j, j ≤ k → 0 < (x j).1) (hprev : ∀ j, j < k → x j = y j)
    (hsame : (x k).1 = (y k).1) (hdiff : (x k).2 ≠ (y k).2) :
    (∀ n, n ≤ k → readEnergy x n = readEnergy y n) ∧
      readEnergy x (k+1) ≠ readEnergy y (k+1) := by
  induction k generalizing x y with
  | zero =>
    constructor
    · intro n hn
      obtain rfl : n = 0 := by omega
      exact congrArg (fun z : ℝ => z^2) hsame
    · intro e
      change lower (x 0).1 (x 0).2 ^ 2 = lower (y 0).1 (y 0).2 ^ 2 at e
      exact hdiff (infer_gate (hp 0 le_rfl).ne' (congrArg (fun z : ℝ => z^2) hsame) e).1
  | succ k ih =>
    have hs : (cycle x k).1 = (cycle y k).1 := next_even (fun i hi => hprev i (by omega))
    have hd : (cycle x k).2 ≠ (cycle y k).2 := by
      change lower (upper (x k).1 (x k).2) (lower (x (k+1)).1 (x (k+1)).2) ≠
        lower (upper (y k).1 (y k).2) (lower (y (k+1)).1 (y (k+1)).2)
      rw [← hprev k (by omega), ← hsame]
      exact lower_separates (upper_pos (hp k (by omega)) (ha k).2)
        (lower_separates (hp (k+1) le_rfl) hdiff)
    have ht (j : ℕ) (hj : j < k) : cycle x j = cycle y j := by
      apply Prod.ext (next_even (fun i hi => hprev i (by omega)))
      change lower (upper (x j).1 (x j).2) (lower (x (j+1)).1 (x (j+1)).2) =
        lower (upper (y j).1 (y j).2) (lower (y (j+1)).1 (y (j+1)).2)
      rw [hprev j (by omega), hprev (j+1) (by omega)]
    obtain ⟨early, late⟩ := ih (aligned_across (aligned_inside ha))
      (fun j hj => next_positive ha hp j (by omega)) ht hs hd
    constructor
    · intro n hn
      cases n with
      | zero =>
        change (x 0).1 ^ 2 = (y 0).1 ^ 2
        rw [hprev 0 (by omega)]
      | succ n =>
        rw [read_next x n, read_next y n]
        exact early n (by omega)
    · rw [read_next x (k+1), read_next y (k+1)]
      exact late

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.read_next
#print axioms HilbertSpine.Harmonic.lower_separates
#print axioms HilbertSpine.Harmonic.next_even
#print axioms HilbertSpine.Harmonic.next_positive
#print axioms HilbertSpine.Harmonic.first_difference
