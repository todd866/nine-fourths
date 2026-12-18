import Unification.CellBio.Folding.Basin
import Unification.BitFromIt.DimensionLadder

/-!
# What a delay trace can resolve

A trace of length T supplies at most T minus the span of a delay window
complete windows, with subtraction truncated at zero. If one decoded point
per window covers a closed d-dimensional sup-norm ball of positive radius r
to within ε/2 for ε > 0, an explicit grid gives a lower bound on T. Its
grid term grows exponentially with d when r ≥ ε. This bound is for coverage,
without any independence assumption. It does not bound the time to estimate
a single mean, or assert that a particular protein fills such a ball.

In the finite folding example even the entire occupancy trace is independent
of the hidden update. No choice of delays restores that information.

**THESIS.** Visiting enough distinct regions and distinguishing their hidden
states are separate requirements for reconstruction.
-/

namespace Unification.CellBio.Folding

open BitFromIt.DimensionLadder Finset Landauer

/-- Use m intervals, hence m + 1 readings. -/
def delayWindow {T : ℕ} (signal : Fin T → ℝ) (m lag : ℕ)
    (start : Fin (T - m * lag)) (j : Fin (m + 1)) : ℝ :=
  signal ⟨start.val + j.val * lag, by
    have h := Nat.mul_le_mul_right lag (show j.val ≤ m by omega)
    omega⟩

theorem coverage_cost {T d : ℕ} (signal : Fin T → ℝ) (m lag : ℕ)
    (decode : (Fin (m + 1) → ℝ) → ClockedState d)
    (center : ClockedState d) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (covers : ∀ x ∈ Metric.closedBall center r, ∃ i,
      dist x (decode (delayWindow signal m lag i)) ≤ ε / 2) :
    m * lag + (Nat.floor (r / ε) + 1) ^ d ≤ T := by
  classical
  let points := univ.image fun i => decode (delayWindow signal m lag i)
  have hc : Metric.closedBall center r ⊆ ⋃ y ∈ points, Metric.closedBall y (ε / 2) := by
    intro x hx
    obtain ⟨i,hi⟩ := covers x hx
    exact Set.mem_iUnion₂.mpr ⟨_, mem_image_of_mem _ (mem_univ i), Metric.mem_closedBall.mpr hi⟩
  have hgrid := (clocked_closedBall_sepCount_ge_nat center hr hε).trans
    (sepCount_le_closedBall_half_cover points hc)
  have hn : points.card ≤ T - m * lag := by
    simpa using (card_image_le (s := univ) (f := fun i => decode (delayWindow signal m lag i)))
  have hp : 0 < (Nat.floor (r / ε) + 1) ^ d := pow_pos (Nat.succ_pos _) _
  omega

theorem identical_traces {H : Type*} [Fintype H] [DecidableEq H]
    (g f : H → H) (p : ProbDist (Bool × H)) :
    (fun n : ℕ => occupancy (folded H) ((evolve (exampleStep g))^[n] p)) =
    (fun n : ℕ => occupancy (folded H) ((evolve (exampleStep f))^[n] p)) := by
  funext n
  linarith [example_occupancy g p n, example_occupancy f p n]

/-- Even a decoder of the whole occupancy history cannot distinguish a
fixed hidden bit from an alternating one. -/
theorem no_hidden_decoder (p : ProbDist (Bool × Bool))
    (decode : (ℕ → ℝ) → (Bool → Bool)) :
    ¬ ∀ g : Bool → Bool, decode (fun n : ℕ =>
      occupancy (folded Bool) ((evolve (exampleStep g))^[n] p)) = g := by
  intro correct
  have he : (id : Bool → Bool) = Bool.not :=
    (correct id).symm.trans ((congrArg decode (identical_traces id Bool.not p)).trans
      (correct Bool.not))
  exact Bool.false_ne_true (congrFun he false)

end Unification.CellBio.Folding
