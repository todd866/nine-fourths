import Unification.Landauer
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fin.Rev

/-!
# Clocks from coincidence counts and comparison geometry

A finite outcome distribution carries two linked clocks. Coincidence counts
`R_k = ∑ pᵢ^k` sample the Laplace transform of per-outcome surprisal durations
`Zᵢ = −σ log pᵢ`. Shannon entropy budgets mean surprisal; Rényi-2 collision
entropy budgets pairwise coincidence.

Pairwise distances on three points recover which one lies between the other two,
but only up to reversing the order along the line. A function of the symmetric
distance matrix cannot see direction.

## THESIS

Existence of change, measurement of change, and direction of change are three
different things. Comparisons supply the second up to reversal; the third needs
an irreversible write.

Numerical rate checks: `checks/clock_from_comparisons.py`.
-/

namespace Unification.ClockFromComparisons

open Landauer
open scoped BigOperators

variable {n : ℕ} [NeZero n]

/-! ### Coincidence counts and the Laplace link -/

/-- Coincidence probability `R_k`: independent `k` draws from `p` all match. -/
noncomputable def coincidenceProb (p : ProbDist (Fin n)) (k : ℕ) : ℝ :=
  ∑ i : Fin n, p.prob i ^ k

/-- Laplace kernel `pᵢ · exp(−(k−1)(−log pᵢ))` at unit scale `σ = 1`. -/
noncomputable def laplaceCoincidenceTerm (k : ℕ) (pk : ℝ) : ℝ :=
  pk * Real.exp (-((k - 1 : ℝ)) * (-Real.log pk))

/-- **THEOREM**. For `k ≥ 1`, `R_k` is the Laplace sum of durations `−log pᵢ` at exponent `k−1`. -/
theorem coincidence_eq_laplace (p : ProbDist (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    coincidenceProb p k = ∑ i : Fin n, laplaceCoincidenceTerm k (p.prob i) := by
  classical
  simp only [coincidenceProb, laplaceCoincidenceTerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_eq_of_le (p.nonneg i) with hpos | hzero
  · have hp : 0 < p.prob i := hpos
    have hpow : p.prob i ^ k = Real.exp ((k : ℝ) * Real.log (p.prob i)) := by
      simpa [Real.rpow_natCast, mul_comm] using Real.rpow_def_of_pos hp (k : ℝ)
    calc
      p.prob i ^ k = Real.exp ((k : ℝ) * Real.log (p.prob i)) := hpow
      _ = Real.exp (Real.log (p.prob i) + (k - 1 : ℝ) * Real.log (p.prob i)) := by
        congr 1
        push_cast
        ring
      _ = p.prob i * Real.exp ((k - 1 : ℝ) * Real.log (p.prob i)) := by
        simpa [Real.exp_add, Real.exp_log hp, mul_comm] using (Real.exp_add (Real.log (p.prob i)) _).symm
      _ = p.prob i * Real.exp (-((k - 1 : ℝ)) * (-Real.log (p.prob i))) := by
        push_cast; ring_nf
  · have hkpos : 0 < k := by omega
    have hi0 : p.prob i = 0 := hzero.symm
    simp [hi0, zero_pow hkpos.ne', Real.log_zero, Real.exp_zero]

/-! ### Entropic (surprisal) clock -/

/-- Surprisal duration `Zᵢ = −σ log pᵢ` (natural logarithm; `0` at `pᵢ = 0`). -/
noncomputable def surprisalDuration (σ : ℝ) (p : ProbDist (Fin n)) (i : Fin n) : ℝ :=
  -σ * Real.log (p.prob i)

omit [NeZero n] in
/-- **THEOREM**. Mean surprisal duration equals `σ` times Shannon entropy. -/
theorem expected_duration_eq_entropy (σ : ℝ) (p : ProbDist (Fin n)) :
    ∑ i : Fin n, p.prob i * surprisalDuration σ p i = σ * shannonEntropy p := by
  unfold surprisalDuration shannonEntropy Real.negMulLog
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

omit [NeZero n] in
/-- **THEOREM**. A certain outcome has zero surprisal duration. -/
theorem certain_outcome_zero_duration (σ : ℝ) (p : ProbDist (Fin n)) (i : Fin n) (hi : p.prob i = 1) :
    surprisalDuration σ p i = 0 := by
  unfold surprisalDuration
  simp [hi, Real.log_one, mul_zero]

omit [NeZero n] in
/-- **THEOREM**. Rarer positive-probability outcomes carry longer surprisal duration. -/
theorem rarer_outcome_longer (σ : ℝ) (hσ : 0 < σ) (p : ProbDist (Fin n)) {i j : Fin n}
    (hi : 0 < p.prob i) (hij : p.prob i < p.prob j) :
    surprisalDuration σ p i > surprisalDuration σ p j := by
  unfold surprisalDuration
  have hj : 0 < p.prob j := lt_trans hi hij
  have hlog : Real.log (p.prob i) < Real.log (p.prob j) := Real.log_lt_log hi hij
  nlinarith

/-! ### Rényi-2 collision versus Shannon -/

private noncomputable def logJensenPoint {n : ℕ}
    (p : ProbDist (Fin n)) (i : Fin n) : ℝ :=
  if h : 0 < p.prob i then p.prob i else 1

private theorem logJensenPoint_pos {n : ℕ} (p : ProbDist (Fin n)) (i : Fin n) :
    0 < logJensenPoint p i := by
  unfold logJensenPoint
  split_ifs with h <;> positivity

private theorem log_sum_sq_ge_neg_entropy (p : ProbDist (Fin n)) :
    Real.log (coincidenceProb p 2) ≥ -shannonEntropy p := by
  rw [shannonEntropy_eq_neg_sum]
  have hjen :
      Real.log (∑ i : Fin n, p.prob i * logJensenPoint p i) ≥
        ∑ i : Fin n, p.prob i * Real.log (logJensenPoint p i) :=
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun i _ => p.nonneg i) p.sum_eq_one
      fun i _ => Set.mem_Ioi.mpr (logJensenPoint_pos p i)
  have hsq :
      (∑ i : Fin n, p.prob i * logJensenPoint p i) = coincidenceProb p 2 := by
    unfold coincidenceProb logJensenPoint
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hpos
    · simp [sq]
    · have hi' : p.prob i = 0 := le_antisymm (not_lt.mp hpos) (p.nonneg i)
      simp [hi', sq]
  have hlog :
      (∑ i : Fin n, p.prob i * Real.log (logJensenPoint p i)) =
        ∑ i : Fin n, p.prob i * Real.log (p.prob i) := by
    unfold logJensenPoint
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hpos
    · rfl
    · have hi' : p.prob i = 0 := le_antisymm (not_lt.mp hpos) (p.nonneg i)
      simp [hi', Real.log_zero]
  have hmain : Real.log (coincidenceProb p 2) ≥ ∑ i, p.prob i * Real.log (p.prob i) := by
    rw [← hsq]
    simpa [hlog] using hjen
  simpa [neg_neg] using hmain

/-- **THEOREM**. Collision entropy `−log R₂` is at most Shannon entropy. -/
theorem renyi_two_le_shannon (p : ProbDist (Fin n)) :
    -Real.log (coincidenceProb p 2) ≤ shannonEntropy p := by
  linarith [log_sum_sq_ge_neg_entropy p]

/-- **THEOREM**. Uniform weights attain equality (`−log R₂ = H`). -/
theorem renyi_two_eq_shannon_uniform :
    -Real.log (coincidenceProb (ProbDist.uniform (Ω := Fin n)) 2) =
      shannonEntropy (ProbDist.uniform (Ω := Fin n)) := by
  rw [shannonEntropy_uniform (Ω := Fin n), Fintype.card_fin]
  have hsum :
      coincidenceProb (ProbDist.uniform (Ω := Fin n)) 2 = (n : ℝ)⁻¹ := by
    unfold coincidenceProb ProbDist.uniform
    simp [sq, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    field_simp [NeZero.pos n]
  rw [hsum, Real.log_inv]
  field_simp [NeZero.pos n]

/-! ### Order from three-point comparisons -/

section TripleComparisons

variable {X : Type*} [MetricSpace X]

/-- The two indices different from `j`. -/
def otherPair (j : Fin 3) : Fin 3 × Fin 3 :=
  match j with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- Distance between the two points opposite `j`. -/
def oppositeDist (x : Fin 3 → X) (j : Fin 3) : ℝ :=
  let pair := otherPair j
  dist (x pair.1) (x pair.2)

/-- `j` is the middle point when the opposite distance is largest. -/
def isMiddle (x : Fin 3 → X) (j : Fin 3) : Prop :=
  ∀ k : Fin 3, oppositeDist x j ≥ oppositeDist x k

theorem oppositeDist_rev (x : Fin 3 → X) (j : Fin 3) :
    oppositeDist (x ∘ Fin.rev) j = oppositeDist x (Fin.rev j) := by
  fin_cases j <;> simp [oppositeDist, otherPair, Fin.rev, Function.comp_apply] <;> rw [dist_comm]

/-- **THEOREM**. Reversal flips which index is middle; the located point is the same. -/
theorem middle_reversal_invariant (x : Fin 3 → X) (j : Fin 3) :
    isMiddle x j ↔ isMiddle (x ∘ Fin.rev) (Fin.rev j) := by
  simp only [isMiddle]
  constructor
  · intro h k; simpa [oppositeDist_rev, Fin.rev_rev] using h (Fin.rev k)
  · intro h k; simpa [oppositeDist_rev, Fin.rev_rev] using h (Fin.rev k)

/-- **THEOREM**. Index `1` is middle after reversal exactly when it was before. -/
theorem middle_center_reversal_fixed (x : Fin 3 → X) :
    isMiddle x 1 ↔ isMiddle (x ∘ Fin.rev) 1 := by
  simpa using middle_reversal_invariant x 1

/-- Pairwise distance matrix of three ordered points. -/
def distMatrix (x : Fin 3 → X) : Fin 3 → Fin 3 → ℝ := fun i j => dist (x i) (x j)

theorem distMatrix_symm (x : Fin 3 → X) (i j : Fin 3) : distMatrix x i j = distMatrix x j i :=
  dist_comm _ _

theorem distMatrix_rev (x : Fin 3 → X) (i j : Fin 3) :
    distMatrix (x ∘ Fin.rev) i j = distMatrix x (Fin.rev i) (Fin.rev j) := rfl

/-- **THEOREM**. Timestamps removed: the hypothesis `hf` says the functional reads the comparisons
without seeing which label came first (it is unchanged when the labels are reversed). Any such
functional of the distance matrix gives the same value on a sequence and on its reverse, so
pairwise comparisons recover order only up to reversal; the direction needs an irreversible
record. -/
theorem comparisons_blind_to_direction {τ : Type*}
    (f : (Fin 3 → Fin 3 → ℝ) → τ)
    (hf : ∀ M, f M = f (fun i j => M (Fin.rev i) (Fin.rev j)))
    (x : Fin 3 → X) : f (distMatrix x) = f (distMatrix (x ∘ Fin.rev)) := by
  have hM : distMatrix (x ∘ Fin.rev) = fun i j => distMatrix x (Fin.rev i) (Fin.rev j) := by
    funext i j
    simp [distMatrix, distMatrix_rev]
  simpa [hM] using hf (distMatrix x)

end TripleComparisons

/-! Open: whether the Shannon rate and the triple-coincidence decay rate of an independent
binary-oscillator bank share one asymptotic coefficient is not established; a first numerical
estimate did not support a common value, so no premise is stated here. -/

end Unification.ClockFromComparisons
