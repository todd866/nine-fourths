import Unification.HilbertHydrodynamics.BoundaryTrace

/-!
# Recovering a finite part of a trajectory from consecutive readings

Peeling the two layers costs one sample on either side at each depth.
Only the reference trajectory needs nonzero probes. Its competitor
may have arbitrary signs and zeros.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def RecordEq (x y : Ladder) (N : ℕ) := ∀ t, t ≤ N → readEnergy x t = readEnergy y t

structure Seen (x y : Ladder) (N j : ℕ) : Prop where
  first : ∀ t, j ≤ t → t + j ≤ N →
    aAt x t j ^ 2 = aAt y t j ^ 2 ∧ (j ≠ 0 → aAt x t j = aAt y t j)
  output : ∀ t, j ≤ t + 1 → t + j < N → loAt x t j ^ 2 = loAt y t j ^ 2

theorem recover_odd {x y : Ladder} {N j : ℕ} (hp : Probed x)
    (s : Seen x y N j) (t : ℕ) (hj : j ≤ t) (ht : t + j < N) :
    bAt x t j = bAt y t j ∧ hiAt x t j = hiAt y t j :=
  infer_gate (hp t j hj).1 (s.first t hj ht.le).1 (s.output t (by omega) ht)

theorem cross_record {x y : Ladder} {N j : ℕ} (hp : Probed x)
    (s : Seen x y N j) (t : ℕ) (hj : j ≤ t) (ht : t + (j+1) < N) :
    loAt x t (j+1) = loAt y t (j+1) ∧ aAt x (t+1) (j+1) = aAt y (t+1) (j+1) := by
  have hi := (recover_odd hp s t hj (by omega)).2
  have hb := (recover_odd hp s (t+1) (by omega) (by omega)).1
  rw [(boundary_step x t j).1, (boundary_step y t j).1] at hb
  rw [(boundary_step x t j).2, (boundary_step y t j).2]
  exact infer_gate (hp t j hj).2 (congrArg (fun z : ℝ => z^2) hi)
    (congrArg (fun z : ℝ => z^2) hb)

theorem recover_window {x y : Ladder} {N : ℕ} (hp : Probed x) (h : RecordEq x y N)
    (j : ℕ) : Seen x y N j := by
  induction j with
  | zero =>
    constructor
    · intro t _ ht
      exact ⟨h t ht, fun hn => (hn rfl).elim⟩
    · intro t _ ht
      simpa only [readEnergy, base_step] using h (t+1) (by omega)
  | succ j ih =>
    constructor
    · rintro (_|t) hj ht
      · omega
      · have e := (cross_record hp ih t (by omega) (by omega)).2
        exact ⟨congrArg (fun z : ℝ => z^2) e, fun _ => e⟩
    · intro t hj ht
      exact congrArg (fun z : ℝ => z^2) (cross_record hp ih t (by omega) ht).1

theorem center_prefix {x y : Ladder} {n : ℕ} (hp : Probed x)
    (h : RecordEq x y (2*n)) :
    (∀ j, j ≤ n → j ≠ 0 → aAt x n j = aAt y n j) ∧
    (∀ j, j < n → bAt x n j = bAt y n j) :=
  ⟨fun j hj => ((recover_window hp h j).first n hj (by omega)).2,
   fun j hj => (recover_odd hp (recover_window hp h j) n hj.le (by omega)).1⟩

theorem center_extra {x y : Ladder} {n : ℕ} (hp : Probed x)
    (h : RecordEq x y (2*n+1)) :
    bAt x n n = bAt y n n :=
  (recover_odd hp (recover_window hp h n) n le_rfl (by omega)).1

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.recover_odd
#print axioms HilbertSpine.Harmonic.cross_record
#print axioms HilbertSpine.Harmonic.recover_window
#print axioms HilbertSpine.Harmonic.center_prefix
#print axioms HilbertSpine.Harmonic.center_extra
