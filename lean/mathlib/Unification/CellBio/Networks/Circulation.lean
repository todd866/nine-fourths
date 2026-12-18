import Unification.CellBio.Motors.KineticCycle

/-!
# What stationary snapshots miss

For a finite jump process with bidirectional support and a strictly positive
stationary distribution, time reversal preserves that distribution and negates
every edge current. Even the full one-time distribution therefore
fails to determine the direction of a nonzero current. A three-state example
has uniform occupancy and current one third from state zero to state one. The claim
concerns statistics of occupancy alone. Counts of ordered transitions use
additional information.

**THESIS.** The same population record can come from opposite circulations.
-/

noncomputable section
namespace Unification.CellBio.Networks

open Motors.KineticCycle

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (d : MotorStateDiagram S) {π : S → ℝ}

/-- Reverse stationary flows, dividing by the new source probability. -/
def timeReverse (h : d.IsSteadyState π) : MotorStateDiagram S where
  rate i j := π j * d.rate j i / π i
  rate_nonneg i j := div_nonneg (mul_nonneg (h.1 j).le (d.rate_nonneg j i)) (h.1 i).le
  rate_diag i := by simp [d.rate_diag]
  reversible i j := by
    rw [div_pos_iff_of_pos_right (h.1 i), div_pos_iff_of_pos_right (h.1 j),
      mul_pos_iff_of_pos_left (h.1 j), mul_pos_iff_of_pos_left (h.1 i)]
    exact d.reversible j i

theorem reverse_current (h : d.IsSteadyState π) (i j : S) :
    (timeReverse d h).edgeFlux π i j = -d.edgeFlux π i j := by
  simp only [MotorStateDiagram.edgeFlux, timeReverse,
    mul_div_cancel₀ _ (h.1 i).ne', mul_div_cancel₀ _ (h.1 j).ne']
  exact (neg_sub _ _).symm

theorem reverse_stationary (h : d.IsSteadyState π) :
    (timeReverse d h).IsSteadyState π := by
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  simp_rw [reverse_current, Finset.sum_neg_distrib, h.2.2, neg_zero]

/-- No estimator of current from a one-time statistic works for every
stationary diagram on the same states if one has nonzero current. -/
theorem snapshot_obstruction (h : d.IsSteadyState π) (i j : S)
    (hne : d.edgeFlux π i j ≠ 0) {A : Type*} (stat : (S → ℝ) → A) (estimate : A → ℝ) :
    ¬ ∀ (b : MotorStateDiagram S) (p : S → ℝ), b.IsSteadyState p →
      estimate (stat p) = b.edgeFlux p i j := by
  intro correct
  have hf := correct d π h
  have hr := correct (timeReverse d h) π (reverse_stationary d h)
  rw [reverse_current] at hr
  exact hne (by linarith)

theorem direction_obstruction (h : d.IsSteadyState π) (i j : S)
    (hp : 0 < d.edgeFlux π i j) {A : Type*} (stat : (S → ℝ) → A) (predict : A → Prop) :
    ¬ ∀ (b : MotorStateDiagram S) (p : S → ℝ), b.IsSteadyState p →
      (predict (stat p) ↔ 0 < b.edgeFlux p i j) := by
  intro correct
  have pos := (correct d π h).mpr hp
  have rev := (correct (timeReverse d h) π (reverse_stationary d h)).mp pos
  rw [reverse_current] at rev
  linarith

def triangle : MotorStateDiagram (Fin 3) where
  rate i j := if i = j then 0 else if j = i + 1 then 2 else 1
  rate_nonneg i j := by split_ifs <;> norm_num
  rate_diag i := by simp
  reversible i j := by
    by_cases hij : i = j
    · subst j
      simp
    · simp only [if_neg hij, if_neg (Ne.symm hij)]
      split_ifs <;> norm_num

theorem triangle_stationary : triangle.IsSteadyState (fun _ => 1 / 3) := by
  refine ⟨fun _ => by norm_num, by norm_num, fun i => ?_⟩
  fin_cases i <;> norm_num [Fin.sum_univ_succ, MotorStateDiagram.edgeFlux, triangle,
    Fin.reduceFinMk]

theorem triangle_current : triangle.edgeFlux (fun _ => 1 / 3) 0 1 = 1 / 3 := by
  norm_num [MotorStateDiagram.edgeFlux, triangle]

end Unification.CellBio.Networks
end
