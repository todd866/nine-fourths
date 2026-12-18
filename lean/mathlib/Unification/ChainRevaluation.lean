import Unification.ChainBoundary

/-!
# What can one exclusion tell us about a later outcome?

A finite transient band has continuation operator K and immediate success
probability g. The affine update gives the probability of success when a
continuing state is priced by v. The starting guess can be the hitting
probability of the same system without an obstacle. No convergence,
irreducibility or distribution of the starting guess is assumed.
-/

namespace Unification.CellBio.Folding
noncomputable section
open Finset Anthro.Price

variable {I : Type*} (K : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (g : I → ℝ)

def revalue (v : I → ℝ) := g + K v

/-- At each proposal an excluded move is replaced by staying at the
original value u. The original trial probabilities include rejection.
T is the set of excluded proposals. -/
theorem excluded_gain {J : Type*} [DecidableEq J] (s T : Finset J) (w v : J → ℝ)
    (u : ℝ) (baseline : ∑ j ∈ s, w j * v j = u) :
    (∑ j ∈ s, w j * (if j ∈ T then u else v j)) - u =
      ∑ j ∈ s ∩ T, w j * (u - v j) := by
  calc
    _ = (∑ j ∈ s, w j * (if j ∈ T then u else v j)) -
        ∑ j ∈ s, w j * v j := by rw [baseline]
    _ = ∑ j ∈ s, if j ∈ T then w j * (u - v j) else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      split <;> ring
    _ = _ := by
      rw [← sum_filter]
      congr 1

/-- Each extra step propagates the original change through one more
continuation. The increments can have either sign. -/
theorem revalue_increment (v : I → ℝ) (n : ℕ) :
    (revalue K g)^[n+1] v - (revalue K g)^[n] v =
      (K : (I → ℝ) → (I → ℝ))^[n] (revalue K g v - v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n+1), Function.iterate_succ_apply' (revalue K g) n,
      Function.iterate_succ_apply' (K : (I → ℝ) → (I → ℝ)) n, ← ih, map_sub]
    simp only [revalue, add_sub_add_left_eq_sub]
    exact congrArg (fun x => K x - K ((revalue K g)^[n] v))
      (Function.iterate_succ_apply' (revalue K g) n v).symm

/-- The unaccounted part is the original error transported along paths
that remain in the band. -/
theorem revalue_error (f v : I → ℝ) (hf : revalue K g f = f) (n : ℕ) :
    f - (revalue K g)^[n] v = (K : (I → ℝ) → (I → ℝ))^[n] (f - v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_sub]
    calc
      _ = revalue K g f - revalue K g ((revalue K g)^[n] v) := by rw [hf]
      _ = _ := by simp only [revalue, add_sub_add_left_eq_sub]

/-- Within one fixed shape the reference mean is supplied. Centring a
partial forecast removes exactly the mean of the remaining error. -/
theorem revalue_gap (s : Finset I) (q f v : I → ℝ)
    (hf : revalue K g f = f) (n : ℕ) :
    let u := (revalue K g)^[n] v
    wVar s q f - boundaryGain s q f 1 (fun i => u i - wMean s q u) =
      wVar s q ((K : (I → ℝ) → (I → ℝ))^[n] (f - v)) := by
  let u := (revalue K g)^[n] v
  have h := boundary_ceiling s q f 1 (fun i => u i - wMean s q u)
  simp only [one_pow, one_mul] at h
  rw [← revalue_error K g f v hf n]
  change wVar s q f - boundaryGain s q f 1 (fun i => u i - wMean s q u) = wVar s q (f - u)
  rw [h, wVar_eq_wMean_sq]
  change _ = wMean s q (fun i => (f i - u i - wMean s q (fun j => f j - u j)) ^ 2)
  rw [wMean_sub]
  apply congrArg (wMean s q)
  funext i
  ring

/-- A centred message gives exactly the same gain from any shape-only
baseline b. This lets the receiver use the transparent-chain prediction
without learning the mean over obstructed outcomes of a held shape. -/
theorem centred_baseline (s : Finset I) (q f d : I → ℝ) (b : ℝ)
    (centred : wMean s q d = 0) :
    (∑ i ∈ s, q i * (eventLoss (f i) b - eventLoss (f i) (b + d i))) =
      boundaryGain s q f 1 d := by
  have eq : ∀ a c : ℝ, (∑ i ∈ s, q i * (eventLoss (f i) a - eventLoss (f i) (a + d i))) =
      (∑ i ∈ s, q i * (eventLoss (f i) c - eventLoss (f i) (c + d i))) +
        (2 * (c-a)) * wMean s q d := by
    intro a c
    rw [wMean, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold eventLoss
    ring
  rw [eq b (wMean s q f), centred]
  simp only [boundaryGain, one_mul, sub_self, zero_mul, mul_zero, add_zero]

end
end Unification.CellBio.Folding
