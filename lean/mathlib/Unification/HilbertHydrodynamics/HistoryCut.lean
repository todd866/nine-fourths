import Unification.HilbertHydrodynamics.AgencyReadout
import Unification.TimeFromReversibleWhole

/-!
# Past samples and the finite record on one reversible trajectory

The registrar readout at the present state is the memory obtained by
running the cut from the beginning of the observation window.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.TimeFromReversibleWhole

variable {M : Type} [Fintype M]

def harmonicWhole : ReversibleWhole Ladder := ⟨cycle⟩

def energyCut (update : M → ℝ → M) : FiniteCut Ladder ℝ M where
  obs x := readEnergy x 0
  u := update

theorem record_samples (update : M → ℝ → M) (m : M) (t : ℕ) (x : Ladder) :
    recordAt harmonicWhole (energyCut update) m t x =
      foldHistory (energyCut update) m (fun i : Fin t => readEnergy x i.val) := rfl

theorem registrar_cut_matches (update : M → ℝ → M) (m : M) (k : ℕ) (x : Ladder) :
    (registrar k (foldHistory (energyCut update) m)).readout (run x k) =
      recordAt harmonicWhole (energyCut update) m (k+1) x := by
  have hi : Function.LeftInverse cycle.symm cycle := fun z => cycle.symm_apply_apply z
  have undo : cycle.symm^[k] (run x k) = x := (hi.iterate k) x
  change foldHistory (energyCut update) m (fun i : Fin (k+1) =>
    readEnergy (cycle.symm^[k] (run x k)) i.val) = _
  rw [undo, record_samples]

theorem finite_history_cut (update : M → ℝ → M) (m : M) (k : ℕ) (f : M → ℝ) :
    ∃ x, Energy x (8/3) ∧ Aligned x ∧ (x 0).1 = 1 ∧
      f (recordAt harmonicWhole (energyCut update) m (k+1) x) ≠ readEnergy x (k+1) := by
  exact no_finite_forecast k (fun samples => f (foldHistory (energyCut update) m samples))

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.record_samples
#print axioms HilbertSpine.Harmonic.registrar_cut_matches
#print axioms HilbertSpine.Harmonic.finite_history_cut
