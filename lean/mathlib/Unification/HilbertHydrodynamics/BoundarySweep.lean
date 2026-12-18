import Unification.HilbertHydrodynamics.BoundaryCone
import Unification.HilbertHydrodynamics.BoundaryLipschitz
import Unification.HilbertHydrodynamics.BoundaryVanishing

/-!
# Continuing an exact observation outside the recovered region

The window argument recovers cell j from time j onwards. To work back
towards the initial state, fix the offset j - t. On the first unknown
diagonal the inverse uses two gates with the same lower input in both
trajectories. Each gate contracts differences in the other input.
Finite energy bounds all differences, so that whole diagonal agrees.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def MatchCell (x y : Ladder) (n j : ℕ) :=
  bAt x n j = bAt y n j ∧ (j ≠ 0 → aAt x n j = aAt y n j)

def Region (x y : Ladder) (k : ℕ) := ∀ n j, j ≤ n+k → MatchCell x y n j

theorem start_region {x y : Ladder} (hp : Probed x)
    (h : ∀ n, readEnergy x n = readEnergy y n) : Region x y 0 := by
  intro n j hj
  have s := recover_window hp (show RecordEq x y (n+j+1) from fun t _ => h t) j
  exact ⟨(recover_odd hp s n hj (by omega)).1, (s.first n hj (by omega)).2⟩

theorem lo_agree {x y : Ladder} {n j : ℕ} (hl : MatchCell x y (n+1) j)
    (hm : MatchCell x y (n+1) (j+1)) : loAt x n (j+1) = loAt y n (j+1) := by
  apply neg_injective
  rw [← (undo_across x n j).2, ← (undo_across y n j).2, hl.1, hm.2 (Nat.succ_ne_zero j)]

theorem cell_cap {x : Ladder} {E : ℝ} (h : Energy x E) (n j : ℕ) :
    aAt x n j ^ 2 + bAt x n j ^ 2 ≤ E :=
  cell_bound (conserved h n).1 j

theorem two_caps {x : Ladder} {E : ℝ} (h : Energy x E) (n j : ℕ) :
    loAt x n j ^ 2 + (-hiAt x n j) ^ 2 ≤ 2*E ∧
    bAt x (n+1) j ^ 2 + (-aAt x (n+1) (j+1)) ^ 2 ≤ 2*E := by
  simp only [loAt, hiAt, neg_sq, balance]
  constructor
  · linarith only [cell_cap h n j, total_nonneg h]
  · linarith only [cell_cap h (n+1) j, cell_cap h (n+1) (j+1),
      sq_nonneg (aAt x (n+1) j), sq_nonneg (bAt x (n+1) (j+1))]

theorem diagonal_estimate {x y : Ladder} {E F q : ℝ} (hx : Energy x E) (hy : Energy y F)
    (hlt : q < 1)
    (hc : ∀ a b c : ℝ, a^2+b^2 ≤ 2*(E+F) → a^2+c^2 ≤ 2*(E+F) →
      |lower a b - lower a c| ≤ q * |b-c|)
    (n j : ℕ) (hl : MatchCell x y (n+1) j) (hm : MatchCell x y (n+1) (j+1)) :
    |aAt x n (j+1) - aAt y n (j+1)| ≤
      q * |aAt x (n+1) (j+2) - aAt y (n+1) (j+2)| := by
  have e := lo_agree hl hm
  have l := hc (loAt x n (j+1)) (-hiAt x n (j+1)) (-hiAt y n (j+1))
    (by linarith only [(two_caps hx n (j+1)).1, total_nonneg hy])
    (by rw [e]; linarith only [(two_caps hy n (j+1)).1, total_nonneg hx])
  rw [(undo_inside x n (j+1)).1, e, (undo_inside y n (j+1)).1,
    neg_sub_neg, abs_sub_comm (hiAt y n (j+1))] at l
  have r := hc (bAt x (n+1) (j+1)) (-aAt x (n+1) (j+2)) (-aAt y (n+1) (j+2))
    (by linarith only [(two_caps hx n (j+1)).2, total_nonneg hy])
    (by rw [hm.1]; linarith only [(two_caps hy n (j+1)).2, total_nonneg hx])
  rw [(undo_across x n (j+1)).1, hm.1, (undo_across y n (j+1)).1,
    neg_sub_neg, abs_sub_comm (aAt y (n+1) (j+2))] at r
  exact l.trans ((mul_le_of_le_one_left (abs_nonneg _) hlt.le).trans r)

theorem extend_region {x y : Ladder} {E F : ℝ} (hx : Energy x E) (hy : Energy y F)
    {k : ℕ} (h : Region x y k) : Region x y (k+1) := by
  obtain ⟨q, hq, hlt, hc⟩ := lower_contract
    (show 0 ≤ 2*(E+F) by linarith only [total_nonneg hx, total_nonneg hy])
  let d := fun n => |aAt x n (n+k+1) - aAt y n (n+k+1)|
  have hb (n : ℕ) : d n ≤ E + F + 2 := by
    let j := n+k+1
    have ca := cell_cap hx n j
    have cb := cell_cap hy n j
    change |aAt x n j - aAt y n j| ≤ _
    rw [abs_le]
    constructor <;> nlinarith only [ca, cb, sq_nonneg (bAt x n j), sq_nonneg (bAt y n j),
      sq_nonneg (aAt x n j - 1), sq_nonneg (aAt y n j + 1),
      sq_nonneg (aAt x n j + 1), sq_nonneg (aAt y n j - 1), total_nonneg hx, total_nonneg hy]
  have hs (n : ℕ) : d n ≤ q * d (n+1) := by
    unfold d
    rw [show n+1+k+1 = n+k+2 by omega]
    exact diagonal_estimate hx hy hlt hc n (n+k) (h _ _ (by omega)) (h _ _ (by omega))
  have diff (n : ℕ) : aAt x n (n+k+1) = aAt y n (n+k+1) :=
    sub_eq_zero.mp (abs_eq_zero.mp (squeeze_stripe hq hlt d (fun _ => abs_nonneg _) hb hs n))
  intro n j hj
  by_cases he : j ≤ n+k
  · exact h n j he
  have ej : j = n+k+1 := by omega
  have hl := lo_agree (n := n) (j := n+k) (h _ _ (by omega)) (h _ _ (by omega))
  rw [← ej] at hl
  have hm := (h (n+1) j (by omega)).1
  have hn := diff (n+1)
  rw [show n+1+k+1 = j+1 by omega] at hn
  have hi : hiAt x n j = hiAt y n j := by
    rw [← (undo_across x n j).1, ← (undo_across y n j).1, hm, hn]
  refine ⟨?_, fun _ => by rw [ej]; exact diff n⟩
  apply neg_injective
  rw [← (undo_inside x n j).2, ← (undo_inside y n j).2, hl, hi]

theorem future_agreement {x y : Ladder} {E F : ℝ} (hx : Energy x E) (hy : Energy y F)
    (hp : Probed x) (h : ∀ n, readEnergy x n = readEnergy y n) (n j : ℕ) :
    MatchCell x y n j := by
  have all (k : ℕ) : Region x y k := by
    induction k with
    | zero => exact start_region hp h
    | succ k ih => exact extend_region hx hy ih
  exact all j n j (by omega)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.start_region
#print axioms HilbertSpine.Harmonic.lo_agree
#print axioms HilbertSpine.Harmonic.cell_cap
#print axioms HilbertSpine.Harmonic.two_caps
#print axioms HilbertSpine.Harmonic.diagonal_estimate
#print axioms HilbertSpine.Harmonic.extend_region
#print axioms HilbertSpine.Harmonic.future_agreement
