import Unification.HilbertHydrodynamics.RescaledCycle
import Unification.HilbertHydrodynamics.ContinuousLadder

/-!
# A uniform one-cycle bound for every mode

The reference v need only be close coordinate by coordinate. The second
layer can see the change made by the first one. This contributes a further
term of order h².
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts

theorem cycle_estimate {h R D : ℝ} (hh : 0 < h) (u v : l2)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hd : ∀ i, |u i - v i| ≤ D) (i : ℕ) :
    |scaledStep h u i - u i - h * velocity v i| ≤ 22*h^2*R^3 + 4*h*R*D := by
  obtain ⟨y,hy,hyb,h0,hzb⟩ := scaled_pairs hh u
  let z := scaledStep h u
  have hr := (norm_nonneg _).trans hu
  have hd0 := (abs_nonneg _).trans (hd 0)
  have U (n : ℕ) : |u n| ≤ R := (entry_le u n).trans hu
  have V (n : ℕ) : |v n| ≤ R := (entry_le v n).trans hv
  have Y (n : ℕ) : |y n| ≤ R := (entry_le y n).trans (hy.le.trans hu)
  have Z (n : ℕ) : |z n| ≤ R := (entry_le z n).trans ((scaled_norm h u).le.trans hu)
  have dy (n : ℕ) : |y n - v n| ≤ 3*h*R^2+D := by
    refine (abs_sub_le _ (u n) _).trans (add_le_add ?_ (hd _))
    obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, n = 2*j ∨ n = 2*j+1 := ⟨n/2, by omega⟩
    · exact (bond_increment hh hr (hyb j) (U _) (U _) (Y _)).1
    · exact (bond_increment hh hr (hyb j) (U _) (U _) (Y _)).2
  have a (j : ℕ) := bond_error hh hr (hyb j) (U _) (U _) (Y _)
    (V (2*j)) (hd _) (hd (2*j+1))
  have b (j : ℕ) := bond_error hh hr (hzb j) (Y _) (Y _) (Z _)
    (V (2*j+1)) (dy _) (dy (2*j+2))
  obtain rfl | ⟨j,rfl | rfl⟩ : i = 0 ∨ ∃ j : ℕ, i = 2*j+1 ∨ i = 2*j+2 := by
    by_cases e : i = 0
    · exact Or.inl e
    · exact Or.inr ⟨(i-1)/2, by omega⟩
  · rw [h0, velocity, exchange_apply, incoming, zero_sub, mul_neg, sub_neg_eq_add, ← mul_assoc]
    exact (a 0).1.trans (by
      nlinarith only [mul_nonneg (sq_nonneg h) (pow_nonneg hr 3),
        mul_nonneg (mul_nonneg hh.le hr) hd0])
  · have A := abs_le.mp (a j).2
    have B := abs_le.mp (b j).1
    rw [velocity, exchange_apply, incoming]
    apply abs_le.mpr
    constructor <;> linarith only [A.1,A.2,B.1,B.2]
  · have A := (a (j+1)).1
    rw [show 2 * (j+1) = 2*j+2 by omega] at A
    have C := abs_le.mp A
    have B := abs_le.mp (b j).2
    rw [velocity, exchange_apply, incoming]
    apply abs_le.mpr
    constructor <;> linarith only [C.1,C.2,B.1,B.2]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.cycle_estimate
