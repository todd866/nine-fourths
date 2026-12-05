import Unification.FinitePrediction
import Unification.MetatimeArrow

/-!
# The irrational-rotation boundary of finite-window prediction

This module identifies the existing oscillator record lists with the generic
finite observation windows. The attained-orbit witnesses already proved in
`MetatimeArrow.record_step_not_autonomous` then show that the collision
partition strictly refines at every finite length. No finite window equals
the complete-history predictive quotient.

For each fixed window length there exists an ambiguous attained window; the
claim is not that every particular window is ambiguous. The result rules out
a globally correct next-record predictor based only on a fixed finite window.
It does not impose an H1 hypothesis or assert positive entropy rate.
-/

namespace Unification.PredictionBoundary

open FinitePrediction OscillatorArrow

/-- The oscillator's list representation and the generic function representation
contain exactly the same observations, with the initial readout at time zero. -/
theorem recordHistory_eq_ofFn_prefixHistory {S R : Type*}
    (step : S → S) (observe : S → R) (k : ℕ) (x : S) :
    recordHistory step observe k x = List.ofFn (prefixHistory step observe k x) := by
  unfold recordHistory
  congr 1
  funext t
  exact congrArg observe (PulseDynamics.orbit_eq_iterate step x t.val).symm

theorem recordHistory_eq_iff_prefixHistory_eq {S R : Type*}
    (step : S → S) (observe : S → R) (k : ℕ) (x y : S) :
    recordHistory step observe k x = recordHistory step observe k y ↔
      prefixHistory step observe k x = prefixHistory step observe k y := by
  rw [recordHistory_eq_ofFn_prefixHistory, recordHistory_eq_ofFn_prefixHistory,
    List.ofFn_inj]

/-- At every finite horizon, two points on the same attained irrational orbit
have equal windows and different next observations. -/
theorem irrational_prefix_next_witness {θ c : ℝ} (hθ : Irrational θ)
    (hc0 : 0 < c) (hc1 : c < 1) (x : Phase) (k : ℕ) :
    ∃ a b : ℕ,
      prefixHistory (rot θ) (arcReadout c) k (orbit θ x (a : ℤ)) =
        prefixHistory (rot θ) (arcReadout c) k (orbit θ x (b : ℤ)) ∧
      PulseDynamics.history (rot θ) (arcReadout c) (orbit θ x (a : ℤ)) k ≠
        PulseDynamics.history (rot θ) (arcReadout c) (orbit θ x (b : ℤ)) k := by
  obtain ⟨a, b, heq, hne⟩ :=
    ((MetatimeArrow.record_step_not_autonomous hθ hc0 hc1 x).2 k).1
  have hp : prefixHistory (rot θ) (arcReadout c) k (orbit θ x (a : ℤ)) =
      prefixHistory (rot θ) (arcReadout c) k (orbit θ x (b : ℤ)) :=
    (recordHistory_eq_iff_prefixHistory_eq _ _ _ _ _).mp heq
  refine ⟨a, b, hp, ?_⟩
  intro hnext
  apply hne
  apply (recordHistory_eq_iff_prefixHistory_eq _ _ _ _ _).mpr
  exact (prefixCode_succ_iff _ _ _ _ _).mpr ⟨hp, hnext⟩

theorem irrational_no_finite_prediction {θ c : ℝ} (hθ : Irrational θ)
    (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    ¬ NextDetermined (rot θ) (arcReadout c) k := by
  intro h
  obtain ⟨a, b, heq, hne⟩ := irrational_prefix_next_witness hθ hc0 hc1 0 k
  exact hne (h _ _ heq)

/-- The exact finite-window collision partitions never stabilize. -/
theorem irrational_prefixCode_strict {θ c : ℝ} (hθ : Irrational θ)
    (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    prefixCode (rot θ) (arcReadout c) (k + 1) <
      prefixCode (rot θ) (arcReadout c) k := by
  have hle := prefixCode_antitone (rot θ) (arcReadout c) (Nat.le_succ k)
  refine lt_iff_le_not_ge.mpr ⟨hle, ?_⟩
  intro hreverse
  apply irrational_no_finite_prediction hθ hc0 hc1 k
  exact (nextDetermined_iff_partition_stops _ _ _).mpr
    (le_antisymm hreverse hle)

/-- Complete predictive equivalence cannot be represented by any fixed finite
window in this oscillator model. -/
theorem irrational_prefix_ne_historyCode {θ c : ℝ} (hθ : Irrational θ)
    (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    prefixCode (rot θ) (arcReadout c) k ≠
      PulseDynamics.historyCode (rot θ) (arcReadout c) := by
  intro h
  exact irrational_no_finite_prediction hθ hc0 hc1 k
    ((nextDetermined_iff_historyCode _ _ _).mpr h)

/-- Restricting the predictor to actually attained windows does not remove the
obstruction: the separating witnesses already lie on a single attained orbit. -/
theorem irrational_no_window_predictor {θ c : ℝ} (hθ : Irrational θ)
    (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    ¬ ∃ predict : AttainedWindow (rot θ) (arcReadout c) k → Bool,
      ∀ x : Phase,
        predict ⟨prefixHistory (rot θ) (arcReadout c) k x, x, rfl⟩ =
          PulseDynamics.history (rot θ) (arcReadout c) x k := by
  intro h
  exact irrational_no_finite_prediction hθ hc0 hc1 k
    ((exists_predictor_iff _ _ _).mp h)

#print axioms irrational_prefix_next_witness
#print axioms irrational_no_finite_prediction
#print axioms irrational_prefixCode_strict
#print axioms irrational_prefix_ne_historyCode
#print axioms irrational_no_window_predictor

end Unification.PredictionBoundary
