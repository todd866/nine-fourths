import Unification.RecordAnomaly
import Unification.HilbertHydrodynamics.TwoChannel

/-!
# A phase-blind readout cannot recover the three-dimensional sign

The explicit six-mode Euler witness has positive enstrophy production.  Its
negative has the opposite cubic production, while a homogeneous spinor readout
identifies the two states at the outer-product level.  This is a small,
machine-checked obstruction to treating a finite spinor record as a complete
state of the fluid substrate.
-/

namespace HilbertSpine.PhaseObstruction

set_option maxHeartbeats 800000

open Unification.Triads Unification.PhaseCascade
open Unification.RecordAnomaly
open scoped BigOperators

noncomputable section

private theorem navierQuad_neg_neg (T : Unification.Triads.Truncation)
    (u : Unification.Triads.ModeField T) (k : T.K) :
    Unification.Triads.navierQuad T (-u) (-u) k =
      Unification.Triads.navierQuad T u u k := by
  unfold Unification.Triads.navierQuad
  have hA : Unification.Triads.advectRaw T (-u) (-u) k =
      Unification.Triads.advectRaw T u u k := by
    unfold Unification.Triads.advectRaw
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : p.1 + q.1 = k.1 <;> simp [h, kDot]
  rw [hA]

private theorem enstrophyProduction_neg (T : Unification.Triads.Truncation)
    (u : Unification.Triads.ModeField T) :
    enstrophyProduction T (-u) = - enstrophyProduction T u := by
  unfold enstrophyProduction
  have htri (c : Unification.Triads.ModeField T) :
      Unification.Triads.triForm T (-u) (-u) c = Unification.Triads.triForm T u u c := by
    unfold Unification.Triads.triForm
    apply Finset.sum_congr rfl
    intro k hk
    rw [navierQuad_neg_neg T u k]
  rw [htri]
  have hl : negLaplacianMode T (-u) = -(negLaplacianMode T u) := by
    funext k
    simp [negLaplacianMode]
  rw [hl]
  have hlin (c : Unification.Triads.ModeField T) :
      Unification.Triads.triForm T u u (-c) = -Unification.Triads.triForm T u u c := by
    unfold Unification.Triads.triForm
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp [cDot, vecConj]
  rw [hlin]
  simp

private theorem outerProd_neg (ψ : ChannelVec) :
    dyad (-ψ) = dyad ψ := by
  ext i j
  simp [dyad]

/-- The positive six-mode witness and its sign reverse have opposite fluid
production, but every odd spinor readout gives the same outer-product matrix.
The result is independent of how the readout is chosen. -/
theorem witness_sign_obstruction (T : Unification.Triads.Truncation)
    (hsub : Unification.Triads.witnessK ⊆ T.K) :
    ∃ u : Unification.Triads.ModeField T,
      Unification.Triads.IsIncomp T u ∧ Unification.Triads.IsReal T u ∧
      enstrophyProduction T u = 2 ∧ enstrophyProduction T (-u) = -2 ∧
      ∀ (readout : Unification.Triads.ModeField T → ChannelVec),
        (∀ v, readout (-v) = -readout v) →
          dyad (readout (-u)) = dyad (readout u) := by
  refine ⟨stretchWitness T, stretchWitness_isIncomp T, stretchWitness_isReal T, ?_, ?_, ?_⟩
  · unfold enstrophyProduction
    rw [stretchWitness_triForm_negLaplacian T hsub]
    norm_num
  · rw [enstrophyProduction_neg]
    unfold enstrophyProduction
    rw [stretchWitness_triForm_negLaplacian T hsub]
    norm_num
  · intro readout hodd
    rw [hodd]
    exact outerProd_neg _

#print axioms HilbertSpine.PhaseObstruction.witness_sign_obstruction

end
end HilbertSpine.PhaseObstruction
