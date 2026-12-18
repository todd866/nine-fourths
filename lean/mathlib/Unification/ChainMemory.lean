import Unification.CellBio.Folding.Basin
import Unification.Anthro.Price

/-!
# What a previous observation adds at equilibrium

At a fixed current reading, consider the same target event one step before
and one step after. Under detailed balance the excess joint probability
over the independent forecast is the within-group variance of the
microscopic forecast. The zero criterion applies on the stationary support.
-/

namespace Unification.CellBio.Folding
noncomputable section
open Finset Landauer Anthro.Price

variable {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
variable (p : ProbDist X) (K : X → ProbDist X) (r : X → Y) (y : Y) (B : Finset X)

/-- Conditional probability of observing B on both sides, less the square
of the single-step probability conditional on the current record. -/
def returnExcess : ℝ :=
  (∑ i ∈ groupFiber univ r y, (∑ j ∈ B, p.prob j * (K j).prob i) *
    occupancy B (K i)) / groupWeight univ p.prob r y -
    (groupMean univ p.prob r (fun i => occupancy B (K i)) y) ^ 2

theorem returnExcess_eq_variance
    (balance : ∀ i j, p.prob i * (K i).prob j = p.prob j * (K j).prob i)
    (mass : groupWeight univ p.prob r y ≠ 0) :
    returnExcess p K r y B =
      wVar (groupFiber univ r y) (condWeight univ p.prob r y)
        (fun i => occupancy B (K i)) := by
  have incoming (i : X) : (∑ j ∈ B, p.prob j * (K j).prob i) =
      p.prob i * occupancy B (K i) := by
    rw [occupancy, mul_sum]
    exact sum_congr rfl fun j _ => balance j i
  rw [returnExcess, wVar, wCov_eq_mean_mul_sub (condWeight_sum r mass), groupMean, sq]
  congr 1
  rw [sum_div, wMean]
  refine sum_congr rfl fun i _ => ?_
  rw [incoming, condWeight]
  ring

theorem returnExcess_nonneg
    (balance : ∀ i j, p.prob i * (K i).prob j = p.prob j * (K j).prob i)
    (mass : groupWeight univ p.prob r y ≠ 0) :
    0 ≤ returnExcess p K r y B := by
  rw [returnExcess_eq_variance p K r y B balance mass]
  exact wVar_nonneg (fun _ hi => condWeight_nonneg (fun i _ => p.nonneg i) r y hi) _

theorem returnExcess_zero_iff
    (balance : ∀ i j, p.prob i * (K i).prob j = p.prob j * (K j).prob i)
    (mass : groupWeight univ p.prob r y ≠ 0) :
    returnExcess p K r y B = 0 ↔
    ∃ c : ℝ, ∀ i ∈ groupFiber univ r y, p.prob i ≠ 0 → occupancy B (K i) = c := by
  rw [returnExcess_eq_variance p K r y B balance mass]
  constructor
  · intro h
    refine ⟨groupMean univ p.prob r (fun i => occupancy B (K i)) y, ?_⟩
    rw [wVar_eq_wMean_sq, wMean] at h
    have nonneg (i : X) (hi : i ∈ groupFiber univ r y) :
        0 ≤ condWeight univ p.prob r y i :=
      condWeight_nonneg (fun j _ => p.nonneg j) r y hi
    intro i hi posi
    have step := (sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (nonneg j hj) (sq_nonneg _))).mp h i hi
    have hq : condWeight univ p.prob r y i ≠ 0 := div_ne_zero posi mass
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp step).resolve_left hq))
  · rintro ⟨c, hc⟩
    apply wCov_zero_of_eq_on_support (condWeight_sum r mass) _ _ c
    intro i hi hq
    apply hc i hi
    intro hp
    exact hq (by simp [condWeight, hp])

/-- A partial refresh replaces a fraction a of every forecast by a
group constant. Its residual variance scales by the square of 1 − a. -/
theorem refresh_variance {s : Finset X} {q : X → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f : X → ℝ) (c a : ℝ) :
    wVar s q (fun i => (1 - a) * f i + a * c) = (1 - a) ^ 2 * wVar s q f := by
  rw [wVar_add_const hq (fun i => (1 - a) * f i) (a * c), wVar,
    wCov_const_mul_left hq, wCov_const_mul_right hq, wVar]
  ring

end
end Unification.CellBio.Folding
