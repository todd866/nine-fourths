import Unification.HilbertHydrodynamics.HarmonicEscape
import Unification.HilbertHydrodynamics.BoundaryGate

/-!
# A single energy record at the bottom of the ladder

Cell j contains modes 2j and 2j+1. The first layer yields loAt and
hiAt. The second layer couples hiAt to loAt of the next cell.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def aAt (x : Ladder) (n j : ℕ) := (run x n j).1
def bAt (x : Ladder) (n j : ℕ) := (run x n j).2
def loAt (x : Ladder) (n j : ℕ) := lower (aAt x n j) (bAt x n j)
def hiAt (x : Ladder) (n j : ℕ) := upper (aAt x n j) (bAt x n j)
def readEnergy (x : Ladder) (n : ℕ) := aAt x n 0 ^ 2

def Probed (x : Ladder) : Prop :=
  ∀ n j, j ≤ n → aAt x n j ≠ 0 ∧ hiAt x n j ≠ 0

theorem base_step (x : Ladder) (n : ℕ) :
    aAt x (n+1) 0 = loAt x n 0 := by
  unfold aAt
  rw [step]
  rfl

theorem boundary_step (x : Ladder) (n j : ℕ) :
    bAt x (n+1) j = lower (hiAt x n j) (loAt x n (j+1)) ∧
    aAt x (n+1) (j+1) = upper (hiAt x n j) (loAt x n (j+1)) := by
  unfold bAt aAt
  rw [step]
  exact ⟨rfl, rfl⟩

theorem undo_across (x : Ladder) (n j : ℕ) :
    lower (bAt x (n+1) j) (-aAt x (n+1) (j+1)) = hiAt x n j ∧
    upper (bAt x (n+1) j) (-aAt x (n+1) (j+1)) = -loAt x n (j+1) := by
  rw [(boundary_step x n j).1, (boundary_step x n j).2]
  exact reverse_pair _ _

theorem undo_inside (x : Ladder) (n j : ℕ) :
    lower (loAt x n j) (-hiAt x n j) = aAt x n j ∧
    upper (loAt x n j) (-hiAt x n j) = -bAt x n j :=
  reverse_pair _ _

theorem probe_positive {x : Ladder} (ha : Aligned x) (h₀ : 0 < (x 0).1)
    (n j : ℕ) (hj : j ≤ n) : 0 < aAt x n j := by
  induction n generalizing j with
  | zero =>
    have e : j = 0 := by omega
    subst j
    exact h₀
  | succ n ih =>
    cases j with
    | zero =>
      rw [base_step]
      exact div_pos (ih 0 (Nat.zero_le _)) (denom_pos _ _)
    | succ j =>
      rw [(boundary_step x n j).2]
      exact upper_pos (upper_pos (ih j (by omega)) (stays ha n j).2)
        (aligned_inside (stays ha n) (j+1)).1

theorem aligned_probed {x : Ladder} (ha : Aligned x) (h₀ : 0 < (x 0).1) :
    Probed x := by
  intro n j hj
  have hp := probe_positive ha h₀ n j hj
  exact ⟨hp.ne', (upper_pos hp (stays ha n j).2).ne'⟩

theorem silent {x : Ladder} (h₀ : (x 0).1 = 0) (n : ℕ) : readEnergy x n = 0 := by
  have e : aAt x n 0 = 0 := by
    induction n with
    | zero => exact h₀
    | succ n ih => rw [base_step, loAt, lower, ih, zero_div]
  rw [readEnergy, e, zero_pow (by decide : (2:ℕ) ≠ 0)]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.base_step
#print axioms HilbertSpine.Harmonic.boundary_step
#print axioms HilbertSpine.Harmonic.undo_across
#print axioms HilbertSpine.Harmonic.undo_inside
#print axioms HilbertSpine.Harmonic.probe_positive
#print axioms HilbertSpine.Harmonic.aligned_probed
#print axioms HilbertSpine.Harmonic.silent
