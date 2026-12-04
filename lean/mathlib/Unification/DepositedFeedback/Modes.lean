import Unification.DepositedFeedback.Transport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Unification.DepositedFeedback

open Unification.ReceiverOnset.Directional

/-- A positive but otherwise arbitrary number of modes. -/
abbrev ModeSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

noncomputable def modeAxis {n : ℕ} (i : Fin (n + 1)) : ModeSpace n :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) i

/-- The same autonomous coordinate permutation is applied at every tick. -/
noncomputable def cycleShift (n : ℕ) : ModeSpace n ≃ₗᵢ[ℝ] ModeSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (n+1))

private theorem norm_modeAxis {n : ℕ} (i : Fin (n+1)) : ‖modeAxis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.norm_eq_one i

private theorem cycleShift_axis (n : ℕ) (i : Fin (n+1)) :
    cycleShift n (modeAxis i) = modeAxis (finRotate _ i) := by
  simp only [modeAxis, EuclideanSpace.basisFun_apply, cycleShift]
  exact LinearIsometryEquiv.piLpCongrLeft_single _ _ _

private theorem cycleShift_axis_iterate (n k : ℕ) (i : Fin (n+1)) :
    (cycleShift n : ModeSpace n → ModeSpace n)^[k] (modeAxis i) =
      modeAxis ((finRotate (n+1) : Fin (n+1) → Fin (n+1))^[k] i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cycleShift_axis]

private theorem cycleShift_reaches_axis (n : ℕ) (i : Fin (n+1)) :
    (cycleShift n : ModeSpace n → ModeSpace n)^[i.val] (modeAxis (0 : Fin (n+1))) = modeAxis i := by
  rw [cycleShift_axis_iterate, ← finCycle_eq_finRotate_iterate (k := i)]
  simp

/-! ## Maintained scalar and moving bulk -/

/-- Two unit inputs keep exactly the same scalar at every tick. Their bulk distance is
preserved, so distinct directions are distinguishable no matter how long the record is watched. -/
theorem same_deposit_preserves_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] E) (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : ℕ) :
    ((advance U)^[k] (org u)).x = 1 ∧ ((advance U)^[k] (org v)).x = 1 ∧
      dist ((advance U)^[k] (org u)).y ((advance U)^[k] (org v)).y = dist u v := by
  rw [advance_org_iterate U u hu, advance_org_iterate U v hv]
  refine ⟨rfl, rfl, ?_⟩
  change dist ((U : E → E)^[k] u) ((U : E → E)^[k] v) = dist u v
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', U.isometry.dist_eq, ih]

/-- At the actual time `i.val`, the integrated state carries mode `i` and the same scalar. -/
theorem cyclic_deposit_reaches_axis (n : ℕ) (i : Fin (n+1)) :
    (advance (cycleShift n))^[i.val] (org (modeAxis (0 : Fin (n+1)))) = org (modeAxis i) := by
  rw [advance_org_iterate _ _ (norm_modeAxis _), cycleShift_reaches_axis]

/-- This one periodic trajectory visits a basis in its first `n+1` ticks. Its orbit
spans all modes, while the scalar deposit remains constant at every time. Orbit span
does not by itself imply mixing, high entropy, or many independent frequencies. -/
theorem cyclic_active_mode_span (n : ℕ) :
    (∀ k : ℕ, ((advance (cycleShift n))^[k] (org (modeAxis (0 : Fin (n+1))))).x = 1) ∧
    Submodule.span ℝ (Set.range (fun k : ℕ =>
      ((advance (cycleShift n))^[k] (org (modeAxis (0 : Fin (n+1))))).y)) = ⊤ := by
  constructor
  · intro k
    rw [advance_org_iterate _ _ (norm_modeAxis _)]
    rfl
  · apply top_unique
    rw [← (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, congrArg Unification.ReceiverOnset.Directional.Field.y (cyclic_deposit_reaches_axis n i)⟩

/-- Over one cycle, the integrated squared response to every linear probe equals its
squared norm. Thus the trajectory has isotropic uncentred second moment even though
the scalar observation never changes. -/
theorem cyclic_probe_energy (n : ℕ) (v : ModeSpace n) :
    ∑ i : Fin (n+1), (inner ℝ
      (((advance (cycleShift n))^[i.val] (org (modeAxis (0 : Fin (n+1))))).y) v)^2 = ‖v‖^2 := by
  simp_rw [cyclic_deposit_reaches_axis]
  exact (EuclideanSpace.basisFun (Fin (n+1)) ℝ).sum_sq_inner_right v

end Unification.DepositedFeedback
