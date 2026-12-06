/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Google DeepMind `formal-papers` (`PaperLib`):
- `PaperLib/Combinatorics/Grid/IntLattice.lean`
- `PaperLib/Probability/RandomWalk/LatticeWalk/Basic.lean`
- `PaperLib/Probability/RandomWalk/LatticeWalk/GreenAsymptotics.lean`
- `PaperLib/Probability/RandomWalk/LatticeWalk/EdgeworthExpansion.lean`
Decoupled from `TauCeti` Markov-chain kernels onto the equivalent elementary
combinatorial transition probability `latticeWalkProb` under `Vendor.PaperLib`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Int
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Elementary Lattice-Walk Primitives on `ℤᵈ`

Minimal pure-Mathlib definitions ported from `PaperLib` (`IntLattice`, `LatticeWalk.Basic`,
`LatticeWalk.GreenAsymptotics`, `LatticeWalk.EdgeworthExpansion`) supporting the discrete-time
local central limit theorem (`Vendor.PaperLib.LatticeWalk.LocalCLT`) and Pólya's dimension
dichotomy (`Vendor.PaperLib.LatticeWalk.PolyaDimension`) without `TauCeti` dependencies.
-/

noncomputable section

open Finset
open scoped Nat

namespace Vendor.PaperLib.Combinatorics.Grid

/-- The `ℓ₁` norm `∑ i : Fin d, (x i).natAbs` of a lattice point `x : Fin d → ℤ`. -/
def intL1Norm {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (x i).natAbs

/-- Definitional unfolding of `intL1Norm`. -/
lemma intL1Norm_def {d : ℕ} (x : Fin d → ℤ) :
    intL1Norm x = ∑ i : Fin d, (x i).natAbs := rfl

@[simp]
lemma intL1Norm_zero (d : ℕ) : intL1Norm (0 : Fin d → ℤ) = 0 := by simp [intL1Norm]

@[simp]
lemma intL1Norm_neg {d : ℕ} (x : Fin d → ℤ) : intL1Norm (-x) = intL1Norm x := by
  simp [intL1Norm]

/-- The `ℓ₁` distance `intL1Norm (x - y)` between two lattice points. -/
def intL1Dist {d : ℕ} (x y : Fin d → ℤ) : ℕ :=
  intL1Norm (x - y)

/-- Definitional unfolding of `intL1Dist`. -/
lemma intL1Dist_def {d : ℕ} (x y : Fin d → ℤ) :
    intL1Dist x y = intL1Norm (x - y) := rfl

@[simp]
lemma intL1Dist_self {d : ℕ} (x : Fin d → ℤ) : intL1Dist x x = 0 := by simp [intL1Dist]

@[simp]
lemma intL1Dist_zero_left {d : ℕ} (x : Fin d → ℤ) : intL1Dist 0 x = intL1Norm x := by
  simp [intL1Dist]

lemma intL1Dist_comm {d : ℕ} (x y : Fin d → ℤ) : intL1Dist x y = intL1Dist y x := by
  rw [intL1Dist_def, intL1Dist_def, ← neg_sub, intL1Norm_neg]

/-- The axis point `m · e_i` in `Fin d → ℤ`. -/
def intAxisPoint (d : ℕ) (i : Fin d) (m : ℤ) : Fin d → ℤ :=
  Pi.single i m

lemma intAxisPoint_def (d : ℕ) (i : Fin d) (m : ℤ) :
    intAxisPoint d i m = Pi.single i m := rfl

@[simp]
lemma intAxisPoint_apply (d : ℕ) (i : Fin d) (m : ℤ) (j : Fin d) :
    intAxisPoint d i m j = if j = i then m else 0 :=
  Pi.single_apply i m j

@[simp]
lemma intL1Norm_intAxisPoint (d : ℕ) (i : Fin d) (m : ℤ) :
    intL1Norm (intAxisPoint d i m) = m.natAbs := by
  rw [intL1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

end Vendor.PaperLib.Combinatorics.Grid

namespace Vendor.PaperLib.ProbabilityTheory

/-- Signed standard basis vector `± e_i` in `Fin d → ℤ` indexed by `(i, b) : Fin d × Bool`,
taking value `+1` at `i` when `b = true`, `-1` at `i` when `b = false`, and `0` elsewhere. -/
def latticeSignedBasis (d : ℕ) (p : Fin d × Bool) : Fin d → ℤ :=
  Pi.single p.1 (if p.2 then 1 else -1)

theorem latticeSignedBasis_def (d : ℕ) (p : Fin d × Bool) :
    latticeSignedBasis d p = Pi.single p.1 (if p.2 then 1 else -1) := rfl

@[simp]
theorem latticeSignedBasis_apply (d : ℕ) (p : Fin d × Bool) (j : Fin d) :
    latticeSignedBasis d p j = if j = p.1 then (if p.2 then 1 else -1) else 0 := by
  simp [latticeSignedBasis, Pi.single_apply]

@[simp]
theorem latticeSignedBasis_true (d : ℕ) (i : Fin d) :
    latticeSignedBasis d (i, true) = Pi.single i 1 := rfl

@[simp]
theorem latticeSignedBasis_false (d : ℕ) (i : Fin d) :
    latticeSignedBasis d (i, false) = -Pi.single i 1 := by
  ext j
  by_cases hij : j = i <;> simp [latticeSignedBasis, hij]

/-- Coordinate sum of any signed basis vector is `± 1`. -/
theorem sum_latticeSignedBasis (d : ℕ) (p : Fin d × Bool) :
    ∑ i : Fin d, latticeSignedBasis d p i = if p.2 then 1 else -1 := by
  simp [latticeSignedBasis]

/-- Squared Euclidean norm `∑ j : Fin d, (x j : ℝ) ^ 2` of a lattice point `x : Fin d → ℤ`. -/
def latticeNormSq {d : ℕ} (x : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d, (x j : ℝ) ^ 2

theorem latticeNormSq_def {d : ℕ} (x : Fin d → ℤ) :
    latticeNormSq x = ∑ j : Fin d, (x j : ℝ) ^ 2 := rfl

theorem latticeNormSq_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ latticeNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem latticeNormSq_zero (d : ℕ) : latticeNormSq (0 : Fin d → ℤ) = 0 := by
  simp [latticeNormSq_def]

@[simp]
theorem latticeNormSq_neg {d : ℕ} (x : Fin d → ℤ) : latticeNormSq (-x) = latticeNormSq x := by
  simp [latticeNormSq_def]

/-- Elementary exponential-decay bound `exp (-a * x) ≤ n! / a ^ n * x ^ (-n)` for `a, x > 0`. -/
theorem exp_neg_mul_rpow_le {a : ℝ} (ha : 0 < a) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-a * x) ≤ (n ! : ℝ) / a ^ n * x ^ (-(n : ℝ)) := by
  have hterm : (a * x) ^ n / (n ! : ℝ) ≤ Real.exp (a * x) :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg ha.le hx.le) (n + 1))
  rw [show Real.exp (-a * x) = (Real.exp (a * x))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
    Real.rpow_neg hx.le, Real.rpow_natCast]
  exact (inv_anti₀ (by positivity) hterm).trans_eq (by rw [inv_div, mul_pow]; field_simp)

/-- Real-valued `n`-step transition probability of the `d`-dimensional simple symmetric random walk
on `Fin d → ℤ` from `x` to `y`: the fraction of length-`n` nearest-neighbour paths
`w : Fin n → Fin d × Bool` satisfying `x + ∑ t, latticeSignedBasis d (w t) = y`.
Matches PaperLib's `((latticeWalk d ^ n) x).real {y}` identically. -/
def latticeWalkProb (d n : ℕ) (x y : Fin d → ℤ) : ℝ :=
  ((Finset.univ.filter fun w : Fin n → Fin d × Bool ↦
      x + ∑ t : Fin n, latticeSignedBasis d (w t) = y).card : ℝ) / ((2 * d : ℝ) ^ n)

theorem latticeWalkProb_def (d n : ℕ) (x y : Fin d → ℤ) :
    latticeWalkProb d n x y =
      ((Finset.univ.filter fun w : Fin n → Fin d × Bool ↦
          x + ∑ t : Fin n, latticeSignedBasis d (w t) = y).card : ℝ) / ((2 * d : ℝ) ^ n) := rfl

theorem latticeWalkProb_nonneg (d n : ℕ) (x y : Fin d → ℤ) : 0 ≤ latticeWalkProb d n x y := by
  unfold latticeWalkProb
  positivity

theorem latticeWalkProb_le_one (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    latticeWalkProb d n x y ≤ 1 := by
  unfold latticeWalkProb
  have hd : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  rw [div_le_one (pow_pos hd n)]
  have hcard : (Finset.univ.filter fun w : Fin n → Fin d × Bool ↦
      x + ∑ t : Fin n, latticeSignedBasis d (w t) = y).card ≤ (2 * d) ^ n := by
    calc (Finset.univ.filter fun w : Fin n → Fin d × Bool ↦
            x + ∑ t : Fin n, latticeSignedBasis d (w t) = y).card
        ≤ (Finset.univ : Finset (Fin n → Fin d × Bool)).card := Finset.card_filter_le _ _
      _ = Fintype.card (Fin n → Fin d × Bool) := Finset.card_univ
      _ = (d * 2) ^ n := by simp [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin]
      _ = (2 * d) ^ n := by rw [mul_comm]
  exact_mod_cast hcard

/-- Translation invariance of `latticeWalkProb`. -/
theorem latticeWalkProb_add_right (d n : ℕ) (x y z : Fin d → ℤ) :
    latticeWalkProb d n (x + z) (y + z) = latticeWalkProb d n x y := by
  unfold latticeWalkProb
  congr 3
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h
  · have h' : (x + ∑ t : Fin n, latticeSignedBasis d (w t)) + z = y + z := by
      simpa [add_assoc, add_comm, add_left_comm] using h
    exact add_right_cancel h'
  · rw [← h]; abel

/-- Diagonal translation invariance: return probability is independent of the starting point `x`. -/
theorem latticeWalkProb_self_eq_zero (d n : ℕ) (x : Fin d → ℤ) :
    latticeWalkProb d n x x = latticeWalkProb d n 0 0 := by
  simpa using latticeWalkProb_add_right d n 0 0 x

/-- Odd-step return probability vanishes identically. -/
theorem latticeWalkProb_odd_self (d k : ℕ) (x : Fin d → ℤ) :
    latticeWalkProb d (2 * k + 1) x x = 0 := by
  unfold latticeWalkProb
  have hempty : (Finset.univ.filter fun w : Fin (2 * k + 1) → Fin d × Bool ↦
      x + ∑ t : Fin (2 * k + 1), latticeSignedBasis d (w t) = x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _ hw
    have hsum0 : ∑ t : Fin (2 * k + 1), latticeSignedBasis d (w t) = 0 := by
      simpa using eq_sub_of_add_eq' hw
    have hcoord : (0 : ℤ) = ∑ t : Fin (2 * k + 1), if (w t).2 then (1 : ℤ) else -1 := by
      calc (0 : ℤ) = ∑ j : Fin d, (0 : Fin d → ℤ) j := by simp
        _ = ∑ j : Fin d, (∑ t : Fin (2 * k + 1), latticeSignedBasis d (w t)) j := by rw [hsum0]
        _ = ∑ t : Fin (2 * k + 1), ∑ j : Fin d, latticeSignedBasis d (w t) j := by
            simp_rw [Finset.sum_apply]; rw [Finset.sum_comm]
        _ = ∑ t : Fin (2 * k + 1), if (w t).2 then (1 : ℤ) else -1 :=
            Finset.sum_congr rfl fun t _ ↦ sum_latticeSignedBasis d (w t)
    have hdvd : (2 : ℤ) ∣ ∑ t : Fin (2 * k + 1), ((1 : ℤ) + if (w t).2 then (1 : ℤ) else -1) :=
      Finset.dvd_sum fun t _ ↦ by cases (w t).2 <;> simp
    rw [Finset.sum_add_distrib, ← hcoord, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hdvd
    omega
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

end Vendor.PaperLib.ProbabilityTheory
