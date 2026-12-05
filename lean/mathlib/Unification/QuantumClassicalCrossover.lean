import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Quantum–classical crossover: record capacity and pinning cost

An equal-resolution record with `d` axes and `m` values on each axis has room for
`m ^ d` distinguishable entries. An inverse-square cost in the grain `1 / m` is
modeled by a named hypothesis on the cost of resolving one axis.

Mathlib's `Fintype.card_le_of_injective` bounds the number of items an injective
record can store. With the assumed inverse-square cost, this gives a lower bound
on the total cost. For `N > 1`, Mathlib's `Real.add_one_le_exp` gives the minimum
of the relaxed cost at `2 * log N`. The derivative results show strict decrease
up to that point and strict increase thereafter. The crossover is a proposed
interpretation of this capacity and cost model.
-/

namespace Unification.QuantumClassicalCrossover

open Filter Set
open scoped Topology

/-- The inverse-square pinning hypothesis for one axis at grain `1 / m`. -/
def InverseSquarePinning (axisCost : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ m ≥ 1, axisCost m = c * m ^ 2

private theorem resolution_le_of_capacity {N d m : ℝ} (hN : 0 ≤ N) (hd : 0 < d)
    (hm : 0 ≤ m) (hcapacity : N ≤ m ^ d) : N ^ (1 / d) ≤ m := by
  calc
    N ^ (1 / d) ≤ (m ^ d) ^ (1 / d) :=
      Real.rpow_le_rpow hN hcapacity (by positivity)
    _ = m := by rw [← Real.rpow_mul hm, mul_one_div_cancel hd.ne', Real.rpow_one]

/-- The real-valued lower bound on the quadratic pinning cost at sufficient capacity. -/
theorem cost_to_store {N d m c : ℝ} (hN : 0 ≤ N) (hd : 0 < d) (hm : 1 ≤ m)
    (hc : 0 ≤ c) (hcapacity : N ≤ m ^ d) : d * c * N ^ (2 / d) ≤ d * c * m ^ 2 := by
  have hresolution := resolution_le_of_capacity hN hd (zero_le_one.trans hm) hcapacity
  calc
    d * c * N ^ (2 / d) = d * c * (N ^ (1 / d)) ^ 2 := by
      rw [show (2 : ℝ) / d = (1 / d) * 2 by ring, Real.rpow_mul hN, Real.rpow_two]
    _ ≤ d * c * m ^ 2 := by gcongr

/-- An injective finite record pays at least the quadratic cost at the least integer
resolution allowed by the capacity bound. -/
theorem cost_to_store_finite {N d m : ℕ} {axisCost : ℝ → ℝ} {c : ℝ}
    (pinning : InverseSquarePinning axisCost c) (hc : 0 ≤ c) (hd : 0 < d) (hm : 0 < m)
    (record : Fin N → (Fin d → Fin m)) (hinj : Function.Injective record) :
    (d : ℝ) * c * (⌈(N : ℝ) ^ (1 / (d : ℝ))⌉₊ : ℝ) ^ 2 ≤ (d : ℝ) * axisCost m := by
  have hcapacity : N ≤ m ^ d := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective record hinj
  have hcapacityReal : (N : ℝ) ≤ (m : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hcapacity
  have hresolution := resolution_le_of_capacity (Nat.cast_nonneg N) (Nat.cast_pos.mpr hd)
    (Nat.cast_nonneg m) hcapacityReal
  have hceil : (⌈(N : ℝ) ^ (1 / (d : ℝ))⌉₊ : ℝ) ≤ m :=
    Nat.cast_le.mpr (Nat.ceil_le.mpr hresolution)
  rw [pinning m (by exact_mod_cast hm), ← mul_assoc]
  gcongr

/-- The relaxed cost per unit of the pinning coefficient. -/
noncomputable def relaxedCost (N d : ℝ) : ℝ :=
  d * Real.exp (2 * Real.log N / d)

/-- The exponential form is the dimension-dependent factor in `cost_to_store`. -/
theorem relaxedCost_eq_rpow {N : ℝ} (hN : 0 < N) (d : ℝ) :
    relaxedCost N d = d * N ^ (2 / d) := by
  rw [relaxedCost, Real.rpow_def_of_pos hN]
  congr 2
  ring

/-- The relaxed cost has lower bound `2 * exp 1 * log N` on positive dimensions.
For `N > 1`, `optimal_dimension_attained` shows where this bound is attained. -/
theorem optimal_dimension {N d : ℝ} (hd : 0 < d) :
    2 * Real.exp 1 * Real.log N ≤ relaxedCost N d := by
  let x := 2 * Real.log N / d
  have hx : x ≤ Real.exp (x - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (x - 1)
  have hmul : d * x = 2 * Real.log N := by
    dsimp [x]
    field_simp
  calc
    2 * Real.exp 1 * Real.log N = d * (Real.exp 1 * x) := by
      rw [mul_left_comm d (Real.exp 1), hmul]
      ring
    _ ≤ d * (Real.exp 1 * Real.exp (x - 1)) := by gcongr
    _ = relaxedCost N d := by rw [← Real.exp_add, add_comm (1 : ℝ), sub_add_cancel]; rfl

/-- The minimizing dimension is positive and attains the lower bound. -/
theorem optimal_dimension_attained {N : ℝ} (hN : 1 < N) :
    0 < 2 * Real.log N ∧ relaxedCost N (2 * Real.log N) = 2 * Real.exp 1 * Real.log N := by
  have hopt : 0 < 2 * Real.log N := mul_pos two_pos (Real.log_pos hN)
  refine ⟨hopt, ?_⟩
  rw [relaxedCost, div_self hopt.ne']
  ring

private theorem hasDerivAt_scaledReciprocal (a : ℝ) {d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun t : ℝ => a / t) (-a / d ^ 2) d := by
  simpa only [zero_mul, mul_one, zero_sub] using
    (hasDerivAt_const d a).fun_div (hasDerivAt_id' d) hd

/-- The sign of the first derivative is the sign of `1 - 2 * log N / d`. -/
theorem hasDerivAt_relaxedCost (N : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (relaxedCost N)
      (Real.exp (2 * Real.log N / d) * (1 - 2 * Real.log N / d)) d := by
  unfold relaxedCost
  convert (hasDerivAt_id' d).mul (hasDerivAt_scaledReciprocal (2 * Real.log N) hd.ne').exp
    using 1
  field_simp
  ring

/-- The derivative vanishes at the minimizing dimension. -/
theorem deriv_relaxedCost_at_optimum {N : ℝ} (hN : 1 < N) :
    deriv (relaxedCost N) (2 * Real.log N) = 0 := by
  have hopt := (optimal_dimension_attained hN).1
  rw [(hasDerivAt_relaxedCost N hopt).deriv, div_self hopt.ne', sub_self, mul_zero]

/-- The second derivative is positive at every positive dimension when `N > 1`. -/
theorem second_deriv_relaxedCost_pos {N d : ℝ} (hN : 1 < N) (hd : 0 < d) :
    0 < deriv (deriv (relaxedCost N)) d := by
  let a := 2 * Real.log N
  have ha : 0 < a := (optimal_dimension_attained hN).1
  have hratio := hasDerivAt_scaledReciprocal a hd.ne'
  have hform : HasDerivAt (fun t : ℝ => Real.exp (a / t) * (1 - a / t))
      (Real.exp (a / d) * a ^ 2 / d ^ 3) d := by
    convert hratio.exp.mul ((hasDerivAt_const d (1 : ℝ)).sub hratio) using 1
    simp only [Pi.sub_apply]
    field_simp
    ring
  have heq : deriv (relaxedCost N) =ᶠ[𝓝 d]
      (fun t : ℝ => Real.exp (a / t) * (1 - a / t)) := by
    filter_upwards [Ioi_mem_nhds hd] with t ht
    exact (hasDerivAt_relaxedCost N ht).deriv
  rw [(hform.congr_of_eventuallyEq heq).deriv]
  positivity

/-- From either side, moving the relaxed dimension towards the optimum strictly lowers
the cost. The optimum is included in both intervals. -/
theorem collapse_below_optimum_costs {N : ℝ} (hN : 1 < N) :
    StrictAntiOn (relaxedCost N) (Ioc 0 (2 * Real.log N)) ∧
      StrictMonoOn (relaxedCost N) (Ici (2 * Real.log N)) := by
  have hopt := (optimal_dimension_attained hN).1
  constructor
  · refine strictAntiOn_of_deriv_neg (convex_Ioc ..) ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun d hd =>
        (hasDerivAt_relaxedCost N hd.1).continuousAt
    · intro d hd
      rw [interior_Ioc] at hd
      rw [(hasDerivAt_relaxedCost N hd.1).deriv]
      have hratio : 1 < 2 * Real.log N / d := (lt_div_iff₀ hd.1).2 (by simpa using hd.2)
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hratio)
  · refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun d hd =>
        (hasDerivAt_relaxedCost N (hopt.trans_le hd)).continuousAt
    · intro d hd
      rw [interior_Ici] at hd
      have hdpos := hopt.trans hd
      rw [(hasDerivAt_relaxedCost N hdpos).deriv]
      have hratio : 2 * Real.log N / d < 1 := (div_lt_iff₀ hdpos).2 (by simpa using hd)
      exact mul_pos (Real.exp_pos _) (sub_pos.mpr hratio)

end Unification.QuantumClassicalCrossover

#print axioms Unification.QuantumClassicalCrossover.cost_to_store
#print axioms Unification.QuantumClassicalCrossover.cost_to_store_finite
#print axioms Unification.QuantumClassicalCrossover.relaxedCost_eq_rpow
#print axioms Unification.QuantumClassicalCrossover.optimal_dimension
#print axioms Unification.QuantumClassicalCrossover.optimal_dimension_attained
#print axioms Unification.QuantumClassicalCrossover.hasDerivAt_relaxedCost
#print axioms Unification.QuantumClassicalCrossover.deriv_relaxedCost_at_optimum
#print axioms Unification.QuantumClassicalCrossover.second_deriv_relaxedCost_pos
#print axioms Unification.QuantumClassicalCrossover.collapse_below_optimum_costs
