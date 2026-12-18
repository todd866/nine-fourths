import Unification.HilbertHydrodynamics.BoundarySweep
import Unification.HilbertHydrodynamics.BoundaryForecast
import Unification.HilbertHydrodynamics.BoundaryPrecision

/-!
# What the fundamental energy trace determines

A complete noiseless future identifies a finite-energy ladder with
active probes up to the sign at the fundamental. Every finite horizon
admits an ambiguity even on aligned data. Every positive detection
floor admits an ambiguity over the whole future.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def SameUpToSign (x y : Ladder) : Prop :=
  (x 0).1 ^ 2 = (y 0).1 ^ 2 ∧ (x 0).2 = (y 0).2 ∧ ∀ j, x (j+1) = y (j+1)

theorem next_sign {x y : Ladder} (h : SameUpToSign x y) :
    SameUpToSign (cycle x) (cycle y) := by
  have lo : lower (x 0).1 (x 0).2 ^ 2 = lower (y 0).1 (y 0).2 ^ 2 := by
    unfold lower size
    rw [div_pow, div_pow, h.1, h.2.1]
  have hi (j : ℕ) : upper (x j).1 (x j).2 = upper (y j).1 (y j).2 := by
    cases j with
    | zero =>
      unfold upper size
      rw [h.1, h.2.1]
    | succ j => rw [h.2.2 j]
  have odd (j : ℕ) : (cycle x j).2 = (cycle y j).2 := by
    change lower (upper (x j).1 (x j).2) (lower (x (j+1)).1 (x (j+1)).2) =
      lower (upper (y j).1 (y j).2) (lower (y (j+1)).1 (y (j+1)).2)
    rw [hi j, h.2.2 j]
  refine ⟨lo, odd 0, fun j => Prod.ext ?_ (odd (j+1))⟩
  change upper (upper (x j).1 (x j).2) (lower (x (j+1)).1 (x (j+1)).2) =
    upper (upper (y j).1 (y j).2) (lower (y (j+1)).1 (y (j+1)).2)
  rw [hi j, h.2.2 j]

theorem ignores_sign {x y : Ladder} (h : SameUpToSign x y) (n : ℕ) :
    readEnergy x n = readEnergy y n := by
  induction n generalizing x y with
  | zero => exact h.1
  | succ n ih =>
    rw [read_next, read_next y]
    exact ih (next_sign h)

theorem exact_record {x y : Ladder} {E F : ℝ} (hx : Energy x E) (hy : Energy y F)
    (hp : Probed x) :
    (∀ n, readEnergy x n = readEnergy y n) ↔ SameUpToSign x y := by
  refine ⟨fun h => ?_, ignores_sign⟩
  have hcell := future_agreement hx hy hp h 0
  exact ⟨h 0, (hcell 0).1,
    fun j => Prod.ext ((hcell (j+1)).2 (Nat.succ_ne_zero j)) (hcell (j+1)).1⟩

theorem identify {x y : Ladder} {E F : ℝ} (hx : Energy x E) (hy : Energy y F)
    (ha : Aligned x) (hx₀ : 0 < (x 0).1) (hy₀ : 0 ≤ (y 0).1)
    (h : ∀ n, readEnergy x n = readEnergy y n) : x = y := by
  have e := (exact_record hx hy (aligned_probed ha hx₀)).mp h
  funext j
  cases j with
  | zero =>
    apply Prod.ext _ e.2.1
    nlinarith only [e.1, hx₀, hy₀]
  | succ j => exact e.2.2 j

theorem permanently_hidden {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ r s, k < r → k < s → r ≠ s →
      Energy (twoPulse r) 2 ∧ Energy (twoPulse s) 2 ∧
      Aligned (twoPulse r) ∧ Aligned (twoPulse s) ∧
      (twoPulse r 0).1 = 1 ∧ (twoPulse s 0).1 = 1 ∧
      (twoPulse r r).2 - (twoPulse s r).2 = 1 ∧
      (∀ n, detected ε (twoPulse r) n = detected ε (twoPulse s) n) ∧
      ∃ n, readEnergy (twoPulse r) n ≠ readEnergy (twoPulse s) n := by
  obtain ⟨k,h⟩ := floor_tail hε
  refine ⟨k, fun r s hr hs hrs => ?_⟩
  have ar := two_ready r
  have as' := two_ready s
  have diff : (twoPulse r r).2 - (twoPulse s r).2 = 1 := by simp [twoPulse, hrs]
  refine ⟨ar.1, as'.1, ar.2.1, as'.2.1, ar.2.2, as'.2.2, diff,
    fun n => (h r hr n).1.trans (h s hs n).1.symm, ?_⟩
  by_contra! hsame
  have e := identify ar.1 as'.1 ar.2.1 (by rw [ar.2.2]; norm_num)
    (by rw [as'.2.2]; norm_num) hsame
  rw [e, sub_self] at diff
  exact zero_ne_one diff

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.next_sign
#print axioms HilbertSpine.Harmonic.ignores_sign
#print axioms HilbertSpine.Harmonic.exact_record
#print axioms HilbertSpine.Harmonic.identify
#print axioms HilbertSpine.Harmonic.permanently_hidden
