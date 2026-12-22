import Mathlib

/-!
# Core 1 of 3: records and what clearing them costs

A finite distribution, its entropy, a bath, and the second law for a process on a finite state space. Names keep the
chapter that uses them most (`S0`, `S3`).
-/

namespace DimensionalUnification.S0

/-- A discrete probability distribution over a finite type `Ω`. -/
structure ProbDist (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x, prob x = 1

namespace ProbDist

variable {Ω : Type*} [Fintype Ω]

/-- Point-mass distribution concentrated on a single outcome `target`. -/
def pointMass [DecidableEq Ω] (target : Ω) : ProbDist Ω where
  prob x := if x = target then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

end ProbDist

/-- Shannon entropy in nats: `H(p) = -∑ x, p(x) log p(x)` (with `0 * log 0 = 0` in Mathlib). -/
noncomputable def shannonEntropy {Ω : Type*} [Fintype Ω] (p : ProbDist Ω) : ℝ :=
  -∑ x, p.prob x * Real.log (p.prob x)

/-- Shannon entropy of any point mass is `0`. -/
theorem shannonEntropy_pointMass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (target : Ω) :
    shannonEntropy (ProbDist.pointMass target) = 0 := by
  unfold shannonEntropy ProbDist.pointMass
  simp [Finset.sum_ite_eq']

end DimensionalUnification.S0

namespace DimensionalUnification.S3

open DimensionalUnification.S0

/-- A thermal bath at positive energy scale `kT = k_B T > 0`. -/
structure ThermalBath where
  kT : ℝ
  hkT : 0 < kT

/-- A thermodynamic process over finite state space `Ω` obeying the second law
`k_B T (H(initial) - H(final)) ≤ heat`. -/
structure ThermodynamicProcess (Ω : Type*) [Fintype Ω] (bath : ThermalBath) where
  initial : ProbDist Ω
  final : ProbDist Ω
  heat : ℝ
  second_law : bath.kT * (shannonEntropy initial - shannonEntropy final) ≤ heat

end DimensionalUnification.S3
