import Unification.StatAudit.Parity

/-! Exactly uniform proper marginals constrain how a population can protect two sites.
Each bit chooses one of two sites. Failure means a constant assignment. -/
namespace CoordinatedCoverage
open Finset Unification.StatAudit
noncomputable section
variable {n : ℕ}

/-- The two completions of a record missing one participant. -/
theorem completions (μ : BitDist n) (x : Fin n → Bool) (k : Fin n) :
    marginal μ (univ.erase k) x = μ.pmf x + μ.pmf (flipAt x k) := by
  have pair : univ.filter (fun y : Fin n → Bool =>
      ∀ i ∈ univ.erase k, y i = x i) = {x, flipAt x k} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      by_cases e : y k = x k
      · left; funext i
        by_cases hi : i = k
        · exact hi.symm ▸ e
        · exact h i (by simp [hi])
      · right; funext i
        by_cases hi : i = k
        · subst i; simp [flipAt]; cases h1 : x k <;> cases h2 : y k <;> simp_all
        · simpa [flipAt, hi] using h i (by simp [hi])
    · rintro (rfl | rfl) i hi
      · rfl
      · simp [flipAt, (mem_erase.mp hi).1]
  have ne : x ≠ flipAt x k := by
    intro h
    have := congrFun h k
    simp [flipAt] at this
  unfold marginal
  rw [pair, sum_pair ne]

theorem edge_mass (μ : BitDist n)
    (blind : properMarginals μ = properMarginals (uniformDist n))
    (x : Fin n → Bool) (k : Fin n) :
    μ.pmf x + μ.pmf (flipAt x k) = 2 / (2:ℝ)^n := by
  have h := congrFun (congrFun blind ⟨univ.erase k, by simp⟩) x
  change marginal μ (univ.erase k) x = marginal _ (univ.erase k) x at h
  rw [completions, completions] at h
  simp only [uniformDist] at h
  rw [h]; ring

/-- Once the probability of one empty site is fixed, every atom is fixed. -/
theorem forced_law (μ : BitDist n)
    (blind : properMarginals μ = properMarginals (uniformDist n))
    (x : Fin n → Bool) :
    μ.pmf x = if bitParity x = 0 then μ.pmf (fun _ => false)
      else 2 / (2:ℝ)^n - μ.pmf (fun _ => false) := by
  let bits (s : Finset (Fin n)) := fun i => decide (i ∈ s)
  suffices h : ∀ s, μ.pmf (bits s) = if bitParity (bits s) = 0 then
      μ.pmf (fun _ => false) else 2 / (2:ℝ)^n - μ.pmf (fun _ => false) by
    have he : bits (univ.filter fun i => x i) = x := by funext i; simp [bits]
    simpa only [he] using h (univ.filter fun i => x i)
  intro s
  induction s using Finset.induction_on with
  | empty => simp [bits, bitParity]
  | @insert k s hk ih =>
    have e : bits (insert k s) = flipAt (bits s) k := by
      funext i
      by_cases hi : i = k
      · subst i; simp [bits, flipAt, hk]
      · simp [bits,flipAt,hi]
    rw [e, bitParity_flipAt]
    have hm := edge_mass μ blind (bits s) k
    have cases2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases cases2 (bitParity (bits s)) with hz | hz <;>
      simp [hz, show (1:ZMod 2)+1 = 0 by decide] at ih ⊢ <;> linarith

/-- Removing all mass on the all-false string forces odd parity. -/
theorem forced_odd (μ : BitDist n)
    (blind : properMarginals μ = properMarginals (uniformDist n))
    (safe : μ.pmf (fun _ => false) = 0) (x : Fin n → Bool) :
    μ.pmf x = if bitParity x = 0 then 0 else 2 / (2:ℝ)^n := by
  rw [forced_law μ blind x, safe, sub_zero]

/-- For odd population sizes the two extreme assignments together
cost exactly the independent failure probability. -/
theorem odd_failure (μ : BitDist n)
    (blind : properMarginals μ = properMarginals (uniformDist n))
    (odd : Odd n) :
    μ.pmf (fun _ => false) + μ.pmf (fun _ => true) = 2 / (2:ℝ)^n := by
  have h : bitParity (fun _ : Fin n => true) = 1 := by
    simp [bitParity]
    obtain ⟨k,hk⟩ := odd
    rw [hk]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide]
  rw [forced_law μ blind (fun _ => true)]
  simp [h]

theorem all_right_even (even : Even n) : bitParity (fun _ : Fin n => true) = 0 := by
    simp [bitParity]
    obtain ⟨k,hk⟩ := even
    rw [hk]
    push_cast
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Existence using the complement of the library's even-parity law. -/
theorem protect_both (hn : 1 ≤ n) (even : Even n) :
    ∃ μ : BitDist n, properMarginals μ = properMarginals (uniformDist n) ∧
      μ.pmf (fun _ => false) = 0 ∧ μ.pmf (fun _ => true) = 0 := by
  let μ : BitDist n := {
    pmf := fun x => 2*(uniformDist n).pmf x - (evenParityDist n hn).pmf x
    nonneg := by
      intro x
      simp only [uniformDist, evenParityDist]
      split_ifs
      · exact le_of_eq (by ring)
      · simp
    sum_one := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, BitDist.sum_one, BitDist.sum_one]
      norm_num }
  have h := all_right_even even
  refine ⟨μ, ?_, ?_, ?_⟩
  · funext s a
    have eq := congrFun (congrFun (evenParity_same_properMarginals hn) s) a
    unfold properMarginals marginal at eq ⊢
    simp only [μ, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  · simp [μ, uniformDist, evenParityDist, bitParity]; ring
  · simp [μ, uniformDist, evenParityDist, h]; ring

/-- With zero mass on all-false, each one-true assignment has the
displayed positive mass. In the two-site reading it leaves one motor at one site. -/
theorem lone_motor (μ : BitDist n)
    (blind : properMarginals μ = properMarginals (uniformDist n))
    (safe : μ.pmf (fun _ => false) = 0) (k : Fin n) :
    μ.pmf (flipAt (fun _ => false) k) = 2 / (2:ℝ)^n := by
  simpa [safe] using edge_mass μ blind (fun _ => false) k

/-- In an even population, among laws whose proper marginals are all exactly
uniform, only the odd-parity law minimises the chance that either site is empty. -/
theorem optimal_iff (hn : 1 ≤ n) (even : Even n) (μ : BitDist n)
    (blind : properMarginals μ = properMarginals (uniformDist n)) :
    (∀ ν : BitDist n, properMarginals ν = properMarginals (uniformDist n) →
      μ.pmf (fun _ => false) + μ.pmf (fun _ => true) ≤
      ν.pmf (fun _ => false) + ν.pmf (fun _ => true)) ↔
    (∀ x, μ.pmf x = if bitParity x = 0 then 0 else 2 / (2:ℝ)^n) := by
  obtain ⟨ν, hν, left, right⟩ := protect_both hn even
  constructor
  · intro best
    have h := best ν hν
    rw [left,right] at h
    apply forced_odd μ blind
    linarith [μ.nonneg (fun _ => false), μ.nonneg (fun _ => true)]
  · intro oddLaw ρ _
    have eq : ∀ x, μ.pmf x = ν.pmf x :=
      fun x => (oddLaw x).trans (forced_odd ν hν left x).symm
    rw [eq, eq, left, right, zero_add]
    exact add_nonneg (ρ.nonneg _) (ρ.nonneg _)

/-- Sum of the two extreme masses and the masses of their one-flip
neighbours, counted with multiplicity. Reading this sum as a failure
probability requires disjoint events, as for n ≥ 4. -/
theorem two_site_cost (μ : BitDist n)
    (blind : properMarginals μ = properMarginals (uniformDist n)) :
    μ.pmf (fun _ => false) + μ.pmf (fun _ => true) +
      (∑ k : Fin n, (μ.pmf (flipAt (fun _ => false) k) +
        μ.pmf (flipAt (fun _ => true) k))) =
      n * (4 / (2:ℝ)^n) - ((n:ℝ)-1) *
        (μ.pmf (fun _ => false) + μ.pmf (fun _ => true)) := by
  have h : ∀ k : Fin n, μ.pmf (flipAt (fun _ => false) k) +
      μ.pmf (flipAt (fun _ => true) k) =
      4 / (2:ℝ)^n - (μ.pmf (fun _ => false) + μ.pmf (fun _ => true)) := by
    intro k
    linear_combination edge_mass μ blind (fun _ => false) k +
      edge_mass μ blind (fun _ => true) k
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end
end CoordinatedCoverage

#print axioms CoordinatedCoverage.completions
#print axioms CoordinatedCoverage.edge_mass
#print axioms CoordinatedCoverage.forced_law
#print axioms CoordinatedCoverage.forced_odd
#print axioms CoordinatedCoverage.odd_failure
#print axioms CoordinatedCoverage.all_right_even
#print axioms CoordinatedCoverage.protect_both
#print axioms CoordinatedCoverage.lone_motor
#print axioms CoordinatedCoverage.optimal_iff
#print axioms CoordinatedCoverage.two_site_cost
