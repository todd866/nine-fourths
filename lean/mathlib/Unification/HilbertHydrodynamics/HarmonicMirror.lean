import Unification.HilbertHydrodynamics.HarmonicEscape

/-!
# Time reversal of the two-layer update

Negate every amplitude except the fundamental and change the point in
the cycle at which the state is sampled. This involution conjugates
the whole update to its inverse, including the order of the two layers.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def reflect (x : Ladder) (j : ℕ) : ℝ × ℝ :=
  (if j = 0 then (x j).1 else -(x j).1, -(x j).2)

theorem reflect_twice (x : Ladder) : reflect (reflect x) = x := by
  funext j
  by_cases h : j = 0 <;> simp [reflect, h]

theorem reflected_pair (a b : ℝ) :
    lower (-lower a b) (-upper a b) = -a ∧
    upper (-lower a b) (-upper a b) = -b := by
  have l (x y : ℝ) : lower (-x) y = -lower x y := by simp [lower, size, neg_div]
  have u (x y : ℝ) : upper (-x) y = upper x y := by simp [upper, size]
  rw [l, u, (reverse_pair a b).1, (reverse_pair a b).2]
  exact ⟨rfl, rfl⟩

theorem reflect_inside (x : Ladder) : inside (reflect (inside x)) = reflect x := by
  funext j
  cases j with
  | zero => exact Prod.ext (reverse_pair _ _).1 (reverse_pair _ _).2
  | succ j => exact Prod.ext (reflected_pair _ _).1 (reflected_pair _ _).2

theorem reflect_across (x : Ladder) : across (reflect (across x)) = reflect x := by
  funext j
  apply Prod.ext
  · cases j with
    | zero => rfl
    | succ j => exact (reflected_pair (x j).2 (x (j+1)).1).2
  · exact (reflected_pair (x j).2 (x (j+1)).1).1

def mirror (x : Ladder) : Ladder := across (reflect x)

theorem involution (x : Ladder) : mirror (mirror x) = x := by
  rw [mirror, mirror, reflect_across, reflect_twice]

theorem mirror_step (x : Ladder) : mirror (cycle x) = cycle.symm (mirror x) := by
  apply cycle.injective
  rw [Equiv.apply_symm_apply]
  change across (inside (across (reflect (across (inside x))))) = across (reflect x)
  rw [reflect_across, reflect_inside]

theorem mirror_time (x : Ladder) (n : ℕ) :
    cycle.symm^[n] (mirror x) = mirror (run x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, step, mirror_step]

theorem before_reflect (x : Ladder) (j : ℕ) : before (reflect x) j = before x j := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k = 0 <;> simp [cell, reflect, h]

theorem middle_mirror (x : Ladder) (j : ℕ) : middle (mirror x) j = middle x j := by
  rw [mirror, stable_across, middle, middle, before_reflect]
  by_cases h : j = 0 <;> simp [reflect, h]

theorem mirror_cuts (x : Ladder) (n j : ℕ) :
    middle (cycle.symm^[n] (mirror x)) j = middle (run x n) j ∧
    before (cycle.symm^[n+1] (mirror x)) j = before (run x n) j := by
  rw [mirror_time, mirror_time, middle_mirror, step]
  refine ⟨rfl, ?_⟩
  change before (across (reflect (across (inside (run x n))))) j = _
  rw [reflect_across, before_reflect, stable_inside]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.reflect_twice
#print axioms HilbertSpine.Harmonic.reflected_pair
#print axioms HilbertSpine.Harmonic.reflect_inside
#print axioms HilbertSpine.Harmonic.reflect_across
#print axioms HilbertSpine.Harmonic.involution
#print axioms HilbertSpine.Harmonic.mirror_step
#print axioms HilbertSpine.Harmonic.mirror_time
#print axioms HilbertSpine.Harmonic.before_reflect
#print axioms HilbertSpine.Harmonic.middle_mirror
#print axioms HilbertSpine.Harmonic.mirror_cuts
