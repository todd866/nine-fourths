import Unification.AgencyClause
import Unification.HilbertHydrodynamics.BoundarySignal

/-!
# A reversible instance of the finite registrar

At the present state, a registrar encodes the last k+1 boundary energies.
The commit field is the next boundary energy. The argument gives an
observational obstruction to prediction and assumes no thermal mechanism.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.AgencyClause

variable {R : Type} [Fintype R]

def registrar (k : ℕ) (pack : (Fin (k+1) → ℝ) → R) :
    AgencyInterface Ladder (ℝ → Prop) R ℝ where
  step := cycle
  invariant := Energy
  invariant_step x := funext fun E => propext (cycle_energy x E)
  readout w := pack (fun i => readEnergy (cycle.symm^[k] w) i.val)
  commit w := readEnergy w 1

theorem registrar_limit (k : ℕ) (pack : (Fin (k+1) → ℝ) → R) (f : R → ℝ) :
    ∃ w, (registrar k pack).invariant w (8/3) ∧ Aligned w ∧
      f ((registrar k pack).readout w) ≠ (registrar k pack).commit w := by
  obtain ⟨x, he, ha, _, h⟩ := no_finite_forecast k (fun samples => f (pack samples))
  refine ⟨run x k, (conserved he k).1, stays ha k, ?_⟩
  have hi : Function.LeftInverse cycle.symm cycle := fun z => cycle.symm_apply_apply z
  have undo : cycle.symm^[k] (run x k) = x :=
    (hi.iterate k) x
  have next : readEnergy (run x k) 1 = readEnergy x (k+1) := by
    unfold readEnergy aAt
    rw [step x k]
    rfl
  change f (pack (fun i => readEnergy (cycle.symm^[k] (run x k)) i.val)) ≠
    readEnergy (run x k) 1
  rw [undo, next]
  exact h

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.registrar_limit
