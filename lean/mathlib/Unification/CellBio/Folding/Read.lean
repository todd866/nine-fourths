import Unification.FeedbackBound
import Mathlib.Algebra.Group.Units.Equiv

/-!
# What it takes to read a protein

A protein and its water are one whole. When a water molecule meets the chain the whole
turns: the chain's pattern `x` shifts the water's own state `e` to `e + g x` (`hit`). The
turn is reversible. How much of the pattern is then in the water?

* `hot_reads_nothing`: **water that is already completely disordered reads nothing.** After
  the meeting it looks just the same whatever the pattern was.
* `read_le_order`: **what is read is never more than the order the water brought**,
  `log |K|` less its entropy.
* `cold_reads_all`: water in one known state reads all that it touches.
* `read_price`: in energy, `k_B T` times what is read is at most the free energy of the
  water's order.
* `taken_back`: if the meeting is undone, nothing has been read.

Nothing is said about how many molecules `K` stands for. Take it to be all of the water
that meets the chain, in any order, and the bound is on everything it reads.

**Reading.** So being hit is not being read. Warm water strikes a protein without end and
learns nothing. What sets how often a protein is read is the supply of order around it:
how much arrives that is not yet disordered, whether it touches the modes that settle the
fold (`Contest.known_or_chance`), and whether it leaves without giving back what it took.
Each reading uses that order up. In plain warm water, then, the only order there is to write
with is what the chain itself brought, its own free energy (`Budget`).

**Taken, not derived.** That the water's state is independent of the chain's before they
meet, and that a meeting shifts the water by a function of the pattern.

**Not here.** How much of the order round a protein can be used: `Spare`. How many of its modes a
given meeting touches.
-/

namespace Unification.CellBio.Folding.Read

open Unification.Landauer Unification.FeedbackBound

variable {X K : Type*} [Fintype X] [Fintype K] [AddCommGroup K]

/-- The meeting: the pattern shifts the water. It is a turn of the two together. -/
def hit (g : X → K) : X × K ≃ X × K where
  toFun s := (s.1, s.2 + g s.1)
  invFun s := (s.1, s.2 - g s.1)
  left_inv s := by simp
  right_inv s := by simp

/-- The two together after the meeting. -/
def after (p : ProbDist X) (e : ProbDist K) (g : X → K) : ProbDist (X × K) :=
  (p.prod e).mapEquiv (hit g)

omit [Fintype X] in
/-- **Hot water reads nothing.** Shifted by any pattern it looks the same. -/
theorem hot_reads_nothing [Nonempty K] (g : X → K) (x : X) :
    (ProbDist.uniform (Ω := K)).mapEquiv (Equiv.addRight (g x)) = ProbDist.uniform :=
  ProbDist.ext fun _ => rfl

theorem after_fst (p : ProbDist X) (e : ProbDist K) (g : X → K) :
    fstMarginal (after p e g) = p := by
  refine ProbDist.ext fun x => ?_
  change ∑ k, p.prob x * e.prob (k - g x) = p.prob x
  have h : ∑ k, e.prob (k - g x) = 1 :=
    (Fintype.sum_equiv (Equiv.subRight (g x)) _ e.prob fun _ => rfl).trans e.sum_eq_one
  rw [← Finset.mul_sum, h, mul_one]

theorem read_eq (p : ProbDist X) (e : ProbDist K) (g : X → K) :
    mutualInfo (after p e g) = shannonEntropy (sndMarginal (after p e g)) - shannonEntropy e := by
  rw [mutualInfo, after_fst]
  have : shannonEntropy (after p e g) = shannonEntropy p + shannonEntropy e := by
    rw [after, shannonEntropy_mapEquiv, shannonEntropy_prod]
  rw [this]; ring

/-- **No more is read than the order that was brought.** -/
theorem read_le_order (p : ProbDist X) (e : ProbDist K) (g : X → K) :
    mutualInfo (after p e g) ≤ Real.log (Fintype.card K) - shannonEntropy e := by
  rw [read_eq]
  exact sub_le_sub_right (shannonEntropy_le_log_card _) _

/-- So completely disordered water has read exactly nothing. -/
theorem hot_read_zero [Nonempty K] (p : ProbDist X) (g : X → K) :
    mutualInfo (after p (ProbDist.uniform (Ω := K)) g) = 0 := by
  refine le_antisymm ?_ (mutualInfo_nonneg _)
  have h := read_le_order p (ProbDist.uniform (Ω := K)) g
  rwa [shannonEntropy_uniform, sub_self] at h

/-- **Cold water reads all of what it touches.** -/
theorem cold_reads_all [DecidableEq K] (p : ProbDist K) :
    mutualInfo (after p (ProbDist.pointMass 0) id) = shannonEntropy p := by
  rw [read_eq, shannonEntropy_pointMass, sub_zero]
  congr 1
  refine ProbDist.ext fun k => ?_
  change ∑ x, p.prob x * (ProbDist.pointMass (0 : K)).prob (k - x) = p.prob k
  simp [ProbDist.pointMass, sub_eq_zero]

/-- **In energy**: reading is paid for with the free energy of the water's order. -/
theorem read_price (bath : ThermalBath) (p : ProbDist X) (e : ProbDist K) (g : X → K) :
    bath.kT * mutualInfo (after p e g) ≤
      bath.kT * Real.log (Fintype.card K) - bath.kT * shannonEntropy e := by
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (read_le_order p e g) bath.kT_pos.le

/-- **Taken back.** Undo the meeting and the two are as they were. -/
theorem taken_back (p : ProbDist X) (e : ProbDist K) (g : X → K) :
    (after p e g).mapEquiv (hit g).symm = p.prod e :=
  ProbDist.ext fun s => by simp [after, ProbDist.mapEquiv]

#print axioms hot_reads_nothing
#print axioms read_le_order
#print axioms hot_read_zero
#print axioms cold_reads_all
#print axioms read_price
#print axioms taken_back

end Unification.CellBio.Folding.Read
