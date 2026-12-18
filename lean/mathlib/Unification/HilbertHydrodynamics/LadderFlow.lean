import Unification.HilbertHydrodynamics.LadderSpace

/-!
# The nonlinear reversible cycle on the existing real Hilbert space

The cycle preserves each norm. It need not preserve distances between
different trajectories. The move to Hilbert coordinates loses no states
of finite energy and does not require nonnegative amplitudes.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts

def advance (u : l2) : l2 :=
  (pair_onto ((cycle_energy _ _).mpr (pair_energy u))).choose

def retreat (u : l2) : l2 :=
  (pair_onto ((inverse_energy _ _).mpr (pair_energy u))).choose

theorem advance_pairs (u : l2) : pairModes (advance u) = cycle (pairModes u) :=
  (pair_onto ((cycle_energy _ _).mpr (pair_energy u))).choose_spec

theorem retreat_pairs (u : l2) : pairModes (retreat u) = cycle.symm (pairModes u) :=
  (pair_onto ((inverse_energy _ _).mpr (pair_energy u))).choose_spec

def hilbertCycle : l2 ≃ l2 where
  toFun := advance
  invFun := retreat
  left_inv u := by
    apply pair_injective
    rw [retreat_pairs, advance_pairs, Equiv.symm_apply_apply]
  right_inv u := by
    apply pair_injective
    rw [advance_pairs, retreat_pairs, Equiv.apply_symm_apply]

theorem cycle_pairs (u : l2) : pairModes (hilbertCycle u) = cycle (pairModes u) :=
  advance_pairs u

theorem orbit_pairs (u : l2) (n : ℕ) :
    pairModes (hilbertCycle^[n] u) = run (pairModes u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', cycle_pairs, ih, step]

theorem orbit_norm (u : l2) (n : ℕ) : ‖hilbertCycle^[n] u‖ = ‖u‖ := by
  have h := (conserved (pair_energy u) n).1
  rw [← orbit_pairs] at h
  have eq := (pair_energy (hilbertCycle^[n] u)).unique h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

theorem distance_energy (u v : l2) :
    Energy (pairModes u - pairModes v) (dist u v ^ 2) := by
  rw [dist_eq_norm]
  exact pair_energy (u - v)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.advance_pairs
#print axioms HilbertSpine.Harmonic.retreat_pairs
#print axioms HilbertSpine.Harmonic.cycle_pairs
#print axioms HilbertSpine.Harmonic.orbit_pairs
#print axioms HilbertSpine.Harmonic.orbit_norm
#print axioms HilbertSpine.Harmonic.distance_energy
