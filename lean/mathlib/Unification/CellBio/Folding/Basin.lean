import Unification.MixtureKraft
import Unification.Spine.MarkovChain
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# When folded occupancy predicts its own evolution

A finite state can encode many coordinates, including the environment.
Fix a subset of states called folded. Its probability follows a specified
two-state update for every initial distribution exactly when each outside
state enters with the specified probability and each inside state leaves
with the specified probability. Under this
condition, if the sum of entry and exit probabilities lies strictly between
zero and two, occupancy converges geometrically to the stationary weight.
A hidden bit can alternate forever. If two states with the same label
give different next occupancies, every prediction based only on the present
occupancy incurs at least half their gap on one of those preparations.

**THESIS.** An attracting value of a recorded quantity can coexist with
motion among many underlying conformations. The choice of folded set and
the transition probabilities are model inputs.
-/

noncomputable section
namespace Unification.CellBio.Folding

open Landauer MixtureKraft Spine.MarkovChain Finset Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

def occupancy (B : Finset X) (p : ProbDist X) : ℝ := ∑ i ∈ B, p.prob i

def evolve (K : X → ProbDist X) (p : ProbDist X) : ProbDist X :=
  weightedMix p.prob p.nonneg p.sum_eq_one K

variable (B : Finset X) (K : X → ProbDist X)

theorem occupancy_step (p : ProbDist X) :
    occupancy B (evolve K p) = ∑ i, p.prob i * occupancy B (K i) := by
  simp only [occupancy, evolve, weightedMix, mul_sum]
  rw [sum_comm]

theorem occupancy_point (i : X) :
    occupancy B (ProbDist.pointMass i) = if i ∈ B then 1 else 0 := by
  simp [occupancy, ProbDist.pointMass]

theorem step_point (i : X) : occupancy B (evolve K (ProbDist.pointMass i)) =
    occupancy B (K i) := by
  rw [occupancy_step]
  simp [ProbDist.pointMass]

/-- The two-block lumpability test at a fixed observation interval. -/
theorem closed_iff (a b : ℝ) :
    (∀ p, occupancy B (evolve K p) = a + (1 - a - b) * occupancy B p) ↔
    (∀ i, occupancy B (K i) = if i ∈ B then 1 - b else a) := by
  constructor
  · intro h i
    have hi := h (ProbDist.pointMass i)
    rw [step_point, occupancy_point] at hi
    split_ifs at hi ⊢ <;> linarith
  · intro h p
    rw [occupancy_step]
    calc
      _ = ∑ i, (p.prob i * a + (1 - a - b) * (if i ∈ B then p.prob i else 0)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [h]
        split_ifs <;> ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, p.sum_eq_one, one_mul, ← mul_sum,
          sum_ite_mem, univ_inter, occupancy]

theorem relaxation {a b : ℝ} (rows : ∀ i, occupancy B (K i) = if i ∈ B then 1 - b else a)
    (hab : a + b ≠ 0) (p : ProbDist X) (n : ℕ) :
    occupancy B ((evolve K)^[n] p) - stationaryA a b =
      (1 - a - b)^n * (occupancy B p - stationaryA a b) := by
  have fixed : a + (1 - a - b) * stationaryA a b = stationaryA a b := by
    unfold stationaryA
    field_simp
    <;> ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', (closed_iff B K a b).mpr rows, pow_succ', mul_assoc, ← ih]
    linarith

theorem attracting_occupancy {a b : ℝ}
    (rows : ∀ i, occupancy B (K i) = if i ∈ B then 1 - b else a)
    (lo : 0 < a + b) (hi : a + b < 2) (p : ProbDist X) :
    Tendsto (fun n : ℕ => occupancy B ((evolve K)^[n] p)) atTop (𝓝 (stationaryA a b)) := by
  have h : |1 - a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have he := fun n => sub_eq_iff_eq_add.mp (relaxation B K rows lo.ne' p n)
  simp_rw [he]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).mul_const
    (occupancy B p - stationaryA a b)).add_const (stationaryA a b)

theorem hidden_state_error (i j : X) (same : i ∈ B ↔ j ∈ B) (predict : ℝ → ℝ) :
    |occupancy B (K i) - occupancy B (K j)| / 2 ≤
      max |predict (occupancy B (ProbDist.pointMass i)) - occupancy B (K i)|
          |predict (occupancy B (ProbDist.pointMass j)) - occupancy B (K j)| := by
  rw [occupancy_point, occupancy_point, if_congr same rfl rfl]
  generalize predict _ = z
  have h := abs_sub_le (occupancy B (K i)) z (occupancy B (K j))
  rw [abs_sub_comm _ z] at h
  linarith [le_max_left |z - occupancy B (K i)| |z - occupancy B (K j)|,
    le_max_right |z - occupancy B (K i)| |z - occupancy B (K j)|]

/-- Algebraic rescaling of the formula. Only valid probabilities with a
positive sum have the two-state interpretation. -/
theorem same_weight {a b c : ℝ} (hc : c ≠ 0) :
    stationaryA (c * a) (c * b) = stationaryA a b := by
  unfold stationaryA
  rw [← mul_add, mul_div_mul_left _ _ hc]

/-! A finite example with arbitrarily many hidden coordinates. The first bit
is the fold label. Hidden coordinates can follow any deterministic update.
The example is a mathematical control for interpreting occupancy data. -/

variable {H : Type*} [Fintype H] [DecidableEq H]

def folded (H : Type*) [Fintype H] : Finset (Bool × H) :=
  univ.filter fun x => x.1 = true

def exampleStep (g : H → H) (x : Bool × H) : ProbDist (Bool × H) :=
  mixDist (t := if x.1 then 7 / 8 else 3 / 8)
    (by split <;> norm_num) (by split <;> norm_num)
    (ProbDist.pointMass (true, g x.2)) (ProbDist.pointMass (false, g x.2))

theorem example_occupancy (g : H → H) (p : ProbDist (Bool × H)) (n : ℕ) :
    occupancy (folded H) ((evolve (exampleStep g))^[n] p) - 3 / 4 =
      (1 / 2 : ℝ)^n * (occupancy (folded H) p - 3 / 4) := by
  have rows : ∀ i, occupancy (folded H) (exampleStep g i) =
      if i ∈ folded H then 1 - 1 / 8 else 3 / 8 := by
    rintro ⟨u,h⟩
    cases u <;> simp [exampleStep, occupancy, mixDist, sum_add_distrib, ← mul_sum,
      ProbDist.pointMass, folded] <;> norm_num
  have hr := relaxation (folded H) (exampleStep g) (a := 3 / 8) (b := 1 / 8)
    rows (by norm_num) p n
  norm_num [stationaryA] at hr ⊢
  exact hr

theorem hidden_update (g : H → H) (x : Bool × H) :
    occupancy (univ.filter fun y : Bool × H => y.2 = g x.2) (exampleStep g x) = 1 := by
  simp [exampleStep, occupancy, mixDist, sum_add_distrib, ← mul_sum, ProbDist.pointMass]

/-- From a specified starting state the hidden coordinate follows its own
dynamics at every observation time. -/
theorem hidden_path (g : H → H) (x : Bool × H) (n : ℕ) (s : Finset H) :
    occupancy (univ.filter fun y : Bool × H => y.2 ∈ s)
      ((evolve (exampleStep g))^[n] (ProbDist.pointMass x)) =
      if g^[n] x.2 ∈ s then 1 else 0 := by
  induction n generalizing s with
  | zero => by_cases hx : x.2 ∈ s <;> simp [occupancy_point, hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply', occupancy_step, Function.iterate_succ_apply' g]
    have hh := ih (univ.filter fun h => g h ∈ s)
    simp only [mem_filter, mem_univ, true_and] at hh
    rw [← hh]
    unfold occupancy
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : g y.2 ∈ s <;>
      simp [exampleStep, mixDist, sum_add_distrib, ProbDist.pointMass, hy]

theorem example_limit (g : H → H) (p : ProbDist (Bool × H)) :
    Tendsto (fun n : ℕ => occupancy (folded H) ((evolve (exampleStep g))^[n] p))
      atTop (𝓝 (3 / 4 : ℝ)) := by
  have he := fun n => sub_eq_iff_eq_add.mp (example_occupancy g p n)
  simp_rw [he]
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (hp.mul_const (occupancy (folded H) p - 3 / 4)).add_const (3 / 4)

/-- The probability of a true hidden bit switches between zero and one. -/
theorem alternating_bit (x : Bool × Bool) (n : ℕ) :
    let p := fun m : ℕ => occupancy (univ.filter fun y : Bool × Bool => y.2 ∈ ({true} : Finset Bool))
      ((evolve (exampleStep Bool.not))^[m] (ProbDist.pointMass x))
    |p (n + 1) - p n| = 1 := by
  dsimp only
  rw [hidden_path, hidden_path, Function.iterate_succ_apply']
  cases Bool.not^[n] x.2 <;> norm_num

end Unification.CellBio.Folding
end
