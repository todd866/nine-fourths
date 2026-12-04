import Unification.DepositedFeedback.Transport

/-!
# The same deposit supports distinct activity at successive sites

A formed scalar is partitioned between an old pair and a newly available site.
The site supplies one active vector, in its own direction, and a second inactive
channel. The interaction law regenerates the scalar in both systems. Availability
of new sites, their excitation, transport, and the partition event are inputs.
-/
namespace Unification.DepositedFeedback

open Unification.ReceiverOnset Unification.ReceiverOnset.Directional

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def distribute {A B : Type*} [Zero B] (s : Directional.Field A) (v : B) :
    Directional.Field A × Directional.Field B :=
  (⟨s.x / 2, s.y, s.r⟩, ⟨s.x / 2, v, 0⟩)

theorem shares_sum {A B : Type*} [Zero B] (s : Directional.Field A) (v : B) :
    (distribute s v).1.x + (distribute s v).2.x = s.x := by
  dsimp [distribute]; ring

private theorem advance_lifted (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1) (s : State) :
    advance U (liftState u s) = liftState (U u) (step s) := by
  unfold advance
  rw [evolve_lift u hu]
  simp [mapField, liftState]

private theorem lift_trained_eq (u : E) : liftState u trained = org u := by
  simp [liftState, trained, org]

/-- The renewed parent follows its own transport. The recipient acquires its local
direction under a different transport, even in a different inner-product space. -/
theorem shared_deposit_recruits (U : E ≃ₗᵢ[ℝ] E) (V : F ≃ₗᵢ[ℝ] F)
    (u : E) (v : F) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    advance U (distribute (org u) v).1 = org (U u) ∧
    advance V (advance V (distribute (org u) v).2) = org (V (V v)) := by
  have parent : (distribute (org u) v).1 = liftState u ⟨1/2, 1, 1⟩ := by
    simp [distribute, org, liftState]
  have child : (distribute (org u) v).2 = liftState v ⟨1/2, 1, 0⟩ := by
    simp [distribute, org, liftState]
  have h₁ : step ⟨1/2, 1, 1⟩ = trained := by
    apply State.ext <;> norm_num [step, clip, trained]
  have h₂ : step (step ⟨1/2, 1, 0⟩) = trained := by
    apply State.ext <;> norm_num [step, clip, trained]
  constructor
  · rw [parent, advance_lifted U u hu, h₁, lift_trained_eq]
  · rw [child, advance_lifted V v hv, advance_lifted V (V v) ((V.norm_map v).trans hv),
      h₂, lift_trained_eq]

/-- Withholding only the transferred scalar leaves the recipient's second channel
and its deposit silent after every number of free updates. -/
theorem withheld_deposit (V : F ≃ₗᵢ[ℝ] F) (v : F) (n : ℕ) :
    let s := (advance V)^[n] (⟨0, v, 0⟩ : Directional.Field F)
    s.x = 0 ∧ s.r = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hx, hr⟩ := ih
    rw [Function.iterate_succ_apply']
    simp [advance, mapField, evolve, hx, hr, ball, clip]

/-- The next material supplies a local carrier. Only the donor's scalar crosses. -/
noncomputable def nextSite (U : E ≃ₗᵢ[ℝ] E) (v : E) (s : Directional.Field E) :
    Directional.Field E := advance U (advance U (distribute s v).2)

noncomputable def sites (U : ℕ → E ≃ₗᵢ[ℝ] E) (v : ℕ → E) (u : E) : ℕ → Directional.Field E
  | 0 => org u
  | i+1 => nextSite (U i) (v i) (sites U v u i)

/-- In a finite succession, any sequence of available unit carriers and transports
can use the regenerated scalar. The earlier directions need not coincide with the
later ones. The active organisation at the final site is retained explicitly. -/
theorem successive_sites (U : ℕ → E ≃ₗᵢ[ℝ] E) (v : ℕ → E) (hv : ∀ i, ‖v i‖ = 1)
    (u : E) (hu : ‖u‖ = 1) (n : ℕ) :
    sites U v u (n+1) = org (U n (U n (v n))) := by
  induction n with
  | zero => exact (shared_deposit_recruits (U 0) (U 0) u (v 0) hu (hv 0)).2
  | succ n ih =>
    rw [sites, ih]
    exact (shared_deposit_recruits (U n) (U (n+1)) _ _ (by simp [hv]) (hv (n+1))).2

/-- A transport-invariant subspace containing both initial vectors contains
all future vectors. Accessible modes come from the substrate and its couplings. -/
theorem modes_stay_in_subspace (U : E ≃ₗᵢ[ℝ] E) (S : Submodule ℝ E)
    (stable : ∀ z ∈ S, U z ∈ S) (s : Directional.Field E)
    (hy : s.y ∈ S) (hr : s.r ∈ S) (n : ℕ) :
    ((advance U)^[n] s).y ∈ S ∧ ((advance U)^[n] s).r ∈ S := by
  induction n with
  | zero => exact ⟨hy, hr⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨stable _ (S.smul_mem _ (S.add_mem (S.smul_mem _ ih.1) (S.smul_mem _ ih.2))),
      stable _ (S.smul_mem _ (S.add_mem (S.smul_mem _ ih.2) (S.smul_mem _ ih.1)))⟩

end Unification.DepositedFeedback
