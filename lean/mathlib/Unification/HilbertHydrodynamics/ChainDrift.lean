import Unification.HilbertHydrodynamics.ChainStep
import Unification.HilbertHydrodynamics.ChainEstimate

/-!
# A bound on total traffic through the reflecting chain

The weighted sum below distinguishes direction. It is bounded by
three times the conserved energy. A decrease in it measures passage
through the chain even when the cavity is refilled by an echo.
-/

noncomputable section
namespace HilbertSpine.Chain
open Scattering

def WeakReflection (D : Medium) := ∀ j, ‖D.h j‖ ≤ gap j / 12

def outward (P : Ports) (j : ℕ) := w j * ‖P.outgoing j‖ ^ 2
def inward (P : Ports) (j : ℕ) := (3 - w j) * ‖P.incoming j‖ ^ 2

def potential (P : Ports) :=
  ‖P.cavity‖ ^ 2 + (∑' j, outward P j) + ∑' j, inward P j

def crossing (P : Ports) (j : ℕ) :=
  gap j / 2 * (‖P.outgoing j‖ ^ 2 + ‖P.incoming (j+1)‖ ^ 2)

theorem crossing_nonneg (P : Ports) (j : ℕ) : 0 ≤ crossing P j :=
  mul_nonneg (half_pos (gap_pos j)).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem potential_nonneg (P : Ports) : 0 ≤ potential P := by
  have ho (j : ℕ) : 0 ≤ outward P j := mul_nonneg (w_pos j).le (sq_nonneg _)
  have hi (j : ℕ) : 0 ≤ inward P j :=
    mul_nonneg (by linarith only [w_le j] : 0 ≤ 3 - w j) (sq_nonneg _)
  exact add_nonneg (add_nonneg (sq_nonneg _) (tsum_nonneg ho)) (tsum_nonneg hi)

theorem outward_finite {P : Ports} (hp : Admissible P) : Summable (outward P) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (w_pos j).le (sq_nonneg _))
    (fun j => mul_le_of_le_one_left (sq_nonneg _) (w_le j)) hp.2

theorem inward_finite {P : Ports} (hp : Admissible P) : Summable (inward P) := by
  have h : Summable (fun j => ‖P.incoming j‖ ^ 2) := hp.1
  exact Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by linarith only [w_le j] : 0 ≤ 3 - w j) (sq_nonneg _))
    (fun j => mul_le_mul_of_nonneg_right (sub_le_self 3 (w_pos j).le) (sq_nonneg _))
    (h.mul_left 3)

theorem potential_bound {P : Ports} (hp : Admissible P) : potential P ≤ 3 * mass P := by
  have hi : Summable (fun j => ‖P.incoming j‖ ^ 2) := hp.1
  have ho : Summable (fun j => ‖P.outgoing j‖ ^ 2) := hp.2
  have oi := (inward_finite hp).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_right (sub_le_self 3 (w_pos j).le) (sq_nonneg _))
    (hi.mul_left 3)
  have oo := (outward_finite hp).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_right (by linarith only [w_le j] : w j ≤ 3) (sq_nonneg _))
    (ho.mul_left 3)
  rw [tsum_mul_left] at oi oo
  unfold potential mass
  simp only [outward, inward]
  linarith only [oi, oo, sq_nonneg ‖P.cavity‖]

def before (P : Ports) (j : ℕ) := outward P j + inward P (j+1)
def after (P : Ports) (j : ℕ) := outward P (j+1) + inward P j

theorem local_drop {D : Medium} (hd : WeakReflection D) (z : ℂ) (P : Ports) (j : ℕ) :
    crossing P j ≤ before P j - after (tick D z P) j := by
  have h := interior D z P j
  rw [le_sub_iff_add_le, add_comm]
  simp only [before, after, crossing, outward, inward, h.1, h.2, norm_mul,
    D.unitU, D.unitV, one_mul]
  exact scatter_bound j _ _ _ (hd j)

theorem drift {D : Medium} (hd : WeakReflection D) (z : ℂ) {P : Ports} (hp : Admissible P) :
    Summable (crossing P) ∧
    potential (tick D z P) + ‖P.incoming 0‖ ^ 2 + (∑' j, crossing P j) ≤ potential P := by
  let Q := tick D z P
  have hq : Admissible Q := (tick_finite D z P).mpr hp
  have hi := inward_finite hp
  have ho := outward_finite hq
  have hi' := (summable_nat_add_iff 1).mpr hi
  have ho' := (summable_nat_add_iff 1).mpr ho
  have pre : Summable (before P) := (outward_finite hp).add hi'
  have post : Summable (after Q) := ho'.add (inward_finite hq)
  have hsum := pre.sub post
  have hs : Summable (crossing P) :=
    Summable.of_nonneg_of_le (crossing_nonneg P) (local_drop hd z P) hsum
  refine ⟨hs, ?_⟩
  have bound := hs.tsum_le_tsum (local_drop hd z P) hsum
  rw [pre.tsum_sub post] at bound
  unfold before after at bound
  rw [(outward_finite hp).tsum_add hi', ho'.tsum_add (inward_finite hq)] at bound
  have head : ‖Q.cavity‖ ^ 2 + outward Q 0 = ‖P.cavity‖ ^ 2 + ‖P.incoming 0‖ ^ 2 := by
    have h := boundary D z P
    simp only [Q, outward, w_zero, h.1, h.2, norm_mul, D.unitU, one_mul]
    exact balance z (P.cavity, P.incoming 0)
  have root : inward P 0 = 2 * ‖P.incoming 0‖ ^ 2 := by
    rw [inward, w_zero]
    ring
  change potential Q + _ + _ ≤ _
  unfold potential
  rw [hi.tsum_eq_zero_add, ho.tsum_eq_zero_add, root]
  linarith only [head, bound]

end HilbertSpine.Chain

#print axioms HilbertSpine.Chain.crossing_nonneg
#print axioms HilbertSpine.Chain.potential_nonneg
#print axioms HilbertSpine.Chain.outward_finite
#print axioms HilbertSpine.Chain.inward_finite
#print axioms HilbertSpine.Chain.potential_bound
#print axioms HilbertSpine.Chain.local_drop
#print axioms HilbertSpine.Chain.drift
