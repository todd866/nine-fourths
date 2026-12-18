import Unification.HilbertHydrodynamics.ChainDrift

/-!
# Finite traffic through every fixed link

The same estimate works on both halves of a complete trajectory.
At the cavity, a recurrent control is enough to turn finite incident
traffic into eventual escape.
-/

noncomputable section
namespace HilbertSpine.Chain
open Filter Topology Scattering

def traffic (P : Ports) (j : ℕ) := ‖P.incoming 0‖ ^ 2 + crossing P j

theorem traffic_nonneg (P : Ports) (j : ℕ) : 0 ≤ traffic P j :=
  add_nonneg (sq_nonneg _) (crossing_nonneg P j)

theorem pay {D : Medium} (hd : WeakReflection D) (z : ℂ)
    {P : Ports} (hp : Admissible P) (j : ℕ) :
    potential (tick D z P) + traffic P j ≤ potential P := by
  obtain ⟨hs, h⟩ := drift hd z hp
  have lo := hs.sum_le_tsum {j} (fun k _ => crossing_nonneg P k)
  rw [Finset.sum_singleton] at lo
  unfold traffic
  linarith only [lo, h]

theorem budget {f v : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hv : ∀ n, 0 ≤ v n)
    (h : ∀ n, v (n+1) + f n ≤ v n) : Summable f := by
  have bound (n : ℕ) : v n + ∑ k ∈ Finset.range n, f k ≤ v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, h n]
  exact summable_of_sum_range_le hf (fun n => (le_add_of_nonneg_left (hv n)).trans (bound n))

def FiniteVisits (P : ℕ → Ports) := ∀ j, Summable (fun n => traffic (P n) j)

theorem outer_visits {P : ℕ → Ports} (h : FiniteVisits P) (j : ℕ) :
    Summable (fun n => ‖(P n).outgoing j‖ ^ 2 + ‖(P n).incoming (j+1)‖ ^ 2) := by
  have hs : Summable (fun n => crossing (P n) j) :=
    Summable.of_nonneg_of_le (fun _ => crossing_nonneg _ _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) (h j)
  have pos := half_pos (gap_pos j)
  simpa only [crossing, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul] using hs.mul_left (gap j / 2)⁻¹

theorem outgoing_visits {P : ℕ → Ports} (h : FiniteVisits P) (j : ℕ) :
    Summable (fun n => ‖(P n).outgoing j‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun _ => le_add_of_nonneg_right (sq_nonneg _)) (outer_visits h j)

theorem incoming_visits {P : ℕ → Ports} (h : FiniteVisits P) (j : ℕ) :
    Summable (fun n => ‖(P n).incoming j‖ ^ 2) := by
  cases j with
  | zero =>
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => le_add_of_nonneg_right (crossing_nonneg (P n) 0)) (h 0)
  | succ j =>
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) (outer_visits h j)

def Driven (z : ℕ → ℂ) := ∃ b : ℝ, 0 < b ∧ ∀ N : ℕ, ∃ n ≥ N, b < ‖z n‖

def Escapes (P : ℕ → Ports) :=
  FiniteVisits P ∧ Tendsto (fun n => ‖(P n).cavity‖ ^ 2) atTop (𝓝 0)

theorem forward {D : Medium} (hd : WeakReflection D) {P : ℕ → Ports} {z : ℕ → ℂ}
    (step : ∀ n, P (n+1) = tick D (z n) (P n))
    (hp : Admissible (P 0)) (drive : Driven z) :
    (∀ n, Admissible (P n) ∧ mass (P n) = mass (P 0)) ∧ Escapes P := by
  have ok (n : ℕ) : Admissible (P n) ∧ mass (P n) = mass (P 0) := by
    induction n with
    | zero => exact ⟨hp, rfl⟩
    | succ n ih =>
      rw [step]
      exact ⟨(tick_finite _ _ _).mpr ih.1, (tick_mass _ _ ih.1).trans ih.2⟩
  have hv : FiniteVisits P := by
    intro j
    apply budget (v := fun n => potential (P n)) (fun _ => traffic_nonneg _ _)
      (fun _ => potential_nonneg _)
    intro n
    rw [step]
    exact pay hd _ (ok n).1 j
  refine ⟨ok, hv, ?_⟩
  have tr : Trace z (fun n => (P n).cavity) (fun n => (P n).incoming 0)
      (fun n => (mix (z n) ((P n).cavity, (P n).incoming 0)).2) := by
    intro n
    dsimp only
    rw [step, (boundary _ _ _).1]
  exact (escape tr (incoming_visits hv 0) drive).1

theorem backward {D : Medium} (hd : WeakReflection D) {P : ℕ → Ports} {z : ℕ → ℂ}
    (step : ∀ n, P n = tick D (z n) (P (n+1)))
    (hp : Admissible (P 0)) (drive : Driven z) :
    (∀ n, Admissible (P n) ∧ mass (P n) = mass (P 0)) ∧ Escapes P := by
  have ok (n : ℕ) : Admissible (P n) ∧ mass (P n) = mass (P 0) := by
    induction n with
    | zero => exact ⟨hp, rfl⟩
    | succ n ih =>
      have h : Admissible (P (n+1)) :=
        (tick_finite D (z n) _).mp ((step n) ▸ ih.1)
      refine ⟨h, ?_⟩
      exact (tick_mass D (z n) h).symm.trans ((congrArg mass (step n)).symm.trans ih.2)
  have hv : FiniteVisits P := by
    intro j
    apply (summable_nat_add_iff 1).mp
    apply budget (v := fun n => 3 * mass (P 0) - potential (P n)) (fun _ => traffic_nonneg _ _)
    · intro n
      simpa only [(ok n).2] using sub_nonneg.mpr (potential_bound (ok n).1)
    intro n
    have h := pay hd (z n) (ok (n+1)).1 j
    rw [← step n] at h
    linarith only [h]
  refine ⟨ok, hv, ?_⟩
  have hi : Summable (fun n => ‖(P n).outgoing 0 / D.u 0‖ ^ 2) := by
    simpa only [norm_div, D.unitU, div_one] using outgoing_visits hv 0
  have tr : Trace (fun n => -z n) (fun n => (P n).cavity)
      (fun n => (P n).outgoing 0 / D.u 0) (fun n => (P (n+1)).incoming 0) := by
    intro n
    dsimp only
    have ne : D.u 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [D.unitU]; exact one_ne_zero)
    rw [step n, (boundary _ _ _).1, (boundary _ _ _).2, mul_div_cancel_left₀ _ ne]
    exact undo _ _
  exact (escape tr hi (by simpa only [Driven, norm_neg] using drive)).1

end HilbertSpine.Chain

#print axioms HilbertSpine.Chain.traffic_nonneg
#print axioms HilbertSpine.Chain.pay
#print axioms HilbertSpine.Chain.budget
#print axioms HilbertSpine.Chain.outer_visits
#print axioms HilbertSpine.Chain.outgoing_visits
#print axioms HilbertSpine.Chain.incoming_visits
#print axioms HilbertSpine.Chain.forward
#print axioms HilbertSpine.Chain.backward
