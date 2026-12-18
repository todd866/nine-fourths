import Unification.FoldPhaseRelay
import Unification.FoldCollectiveReset

/-!
# Resetting a collective symbol through a noisy chain

Local phase preferences are independent and uniform. The contact is
the endpoint of the phase chain, initialised at zero. Price the reset
of the sum with access only to this contact.
-/

namespace FoldRelayHeat
noncomputable section
open Unification.Landauer Unification.FeedbackBound FoldPhaseRelay
open FoldContactReset FoldCollectiveReset Finset

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def row {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) (a : G) : ProbDist G where
  prob := link t a
  nonneg := link_nonneg h a
  sum_eq_one := link_sum t a

def contact {n : ℕ} {r : Fin n → ℝ} (h : ∀ j, r j ∈ Set.Icc (0:ℝ) 1)
    (x : Fin n → G) : ProbDist G where
  prob := chain r x 0
  nonneg b := by rw [end_law]; exact link_nonneg (strength h) _ _
  sum_eq_one := open_end _ _ _

theorem aggregate {n : ℕ} (i : Fin n) {r : Fin n → ℝ} (h : ∀ j, r j ∈ Set.Icc (0:ℝ) 1) :
    joint (contact (G := G) h) =
      channelJoint (ProbDist.uniform : ProbDist G) (row (strength h)) := by
  have e : contact (G := G) h = fun x => row (strength h) (Unification.PoolRegister.readout x) := by
    funext x
    ext b
    change chain r x 0 b = link _ _ _
    rw [end_law, zero_add]
  rw [e]
  exact collective i _

variable {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1)

private theorem symmetric (t : ℝ) (a b : G) : link t a b = link t b a := by
  simp only [link, eq_comm (a := a)]

theorem uniform_end :
    sndMarginal (channelJoint (ProbDist.uniform : ProbDist G) (row h)) = ProbDist.uniform := by
  ext b
  change ∑ a, (Fintype.card G : ℝ)⁻¹ * link t a b = (Fintype.card G : ℝ)⁻¹
  simp_rw [symmetric t _ b, ← mul_sum, link_sum, mul_one]

theorem posterior (b : G) :
    condDist (channelJoint ProbDist.uniform (row h)) b = row h b := by
  ext a
  have e := sndMarginal_mul_condDist (channelJoint ProbDist.uniform (row h)) a b
  rw [uniform_end h] at e
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (inv_ne_zero hn)
  change (ProbDist.uniform : ProbDist G).prob b * _ = (Fintype.card G : ℝ)⁻¹ * link t b a
  rw [e, symmetric t b a]
  rfl

/-- Entropy in nats. One preferred output, all other outputs equally likely. -/
def residual (q : ℕ) (t : ℝ) :=
  Real.negMulLog (t + (1-t)/q) + ((q-1 : ℕ) : ℝ) * Real.negMulLog ((1-t)/q)

theorem row_entropy (b : G) : shannonEntropy (row h b) = residual (Fintype.card G) t := by
  unfold shannonEntropy
  rw [← add_sum_erase _ _ (mem_univ b)]
  have e : ∑ a ∈ univ.erase b, Real.negMulLog ((row h b).prob a) =
      ∑ _a ∈ univ.erase b, Real.negMulLog ((1-t)/Fintype.card G) := by
    refine sum_congr rfl fun a ha => ?_
    simp [row, link, (mem_erase.mp ha).1]
  rw [e, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ b), card_univ]
  simp [row, link, residual]

/-- Every local strength enters the heat formula through their product.
This is a price for one reset. The chain itself is outside the boundary. -/
theorem reset {n : ℕ} (i : Fin n) {r : Fin n → ℝ} (hr : ∀ j, r j ∈ Set.Icc (0:ℝ) 1)
    (bath : ThermalBath) (a : G) :
    IsLeast (resetHeat bath (joint (contact hr)) a)
      (bath.kT * residual (Fintype.card G) (∏ j, r j)) := by
  rw [aggregate i hr]
  have c := conditional bath (channelJoint ProbDist.uniform (row (strength hr))) a
  rw [mutualInfo_eq_sub_condEntropy, sub_sub_cancel] at c
  simp only [posterior, row_entropy, ← sum_mul, ProbDist.sum_eq_one, one_mul] at c
  exact c

end
end FoldRelayHeat
