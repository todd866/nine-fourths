import Unification.ReceiverOnset

/-!
# A scalar deposit feeding back into transported interior activity

The scalar `Directional.Field.x` records the inner product of the two vector activities.
The original reciprocal update feeds that scalar back into both. A fixed linear
isometry transports the activities after each update. The same transport and
deposition rule are used when the return coupling is removed.
-/
namespace Unification.DepositedFeedback

open Unification.ReceiverOnset
open Unification.ReceiverOnset.Directional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit deposit with both activities aligned along the indicated vector. -/
def org (u : E) : Directional.Field E := ⟨1, u, u⟩

noncomputable def advance (U : E ≃ₗᵢ[ℝ] E) (s : Directional.Field E) : Directional.Field E :=
  mapField U.toLinearIsometry (evolve s)

/-- Transport commutes with the entire reciprocal evolution even off the aligned
family. Thus the internal motion in the moving frame is exactly the original law. -/
theorem advance_iterate (U : E ≃ₗᵢ[ℝ] E) (s : Directional.Field E) (n : ℕ) :
    (advance U)^[n] s = (mapField U.toLinearIsometry)^[n] (evolve^[n] s) := by
  have hc : Function.Commute (mapField U.toLinearIsometry) evolve :=
    fun v => (evolve_isometry U.toLinearIsometry v).symm
  exact congrFun (hc.comp_iterate n) s

/-- The scalar receiver of the three-coordinate model becomes the deposit. -/
private def permute (s : State) : State := ⟨s.r, s.x, s.y⟩

private theorem step_permute (s : State) : step (permute s) = permute (step s) := by
  apply State.ext <;> dsimp [step, permute] <;> congr 1 <;> ring

private noncomputable def embed (u : E) (s : State) : Directional.Field E := liftState u (permute s)

private theorem advance_embed (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1) (s : State) :
    advance U (embed u s) = embed (U u) (step s) := by
  unfold advance embed
  rw [evolve_lift u hu, step_permute]
  simp [liftState, mapField]

private theorem norm_iterate_isometry (U : E ≃ₗᵢ[ℝ] E) (u : E) (n : ℕ) :
    ‖(U : E → E)^[n] u‖ = ‖u‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', U.norm_map, ih]

private theorem embed_trained (u : E) : embed u trained = org u := by
  simp [embed, permute, liftState, trained, org]

/-- Two updates from a blank deposit and aligned activities deposit one unit and
organise both moving activities. No new input is used on either update. -/
theorem deposit_acquisition (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1)
    {b d : ℝ} (hb : 3/4 ≤ b) (hb' : b ≤ 1) (hd : 3/4 ≤ d) (hd' : d ≤ 1) :
    advance U (advance U (⟨0, b • u, d • u⟩ : Directional.Field E)) = org (U (U u)) := by
  change advance U (advance U (embed u (blank b d))) = _
  rw [advance_embed U u hu, advance_embed U (U u) ((U.norm_map u).trans hu),
    acquire_pos hb hb' hd hd', embed_trained]

theorem advance_org (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1) :
    advance U (org u) = org (U u) := by
  simpa only [embed_trained, trained_fixed] using advance_embed U u hu trained

/-- The deposit stays fixed; the two activities follow the full isometric orbit. -/
theorem advance_org_iterate (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1) (n : ℕ) :
    (advance U)^[n] (org u) = org ((U : E → E)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, advance_org U _ ((norm_iterate_isometry U u n).trans hu),
      Function.iterate_succ_apply']

/-- A one-time deletion of the deposit leaves its two source activities intact.
They rebuild it in two undriven updates while undergoing the same transport. -/
theorem wipe_deposit_recovers (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1) :
    advance U (advance U (⟨0, u, u⟩ : Directional.Field E)) = org (U (U u)) := by
  simpa only [one_smul] using deposit_acquisition U u hu
    (b := 1) (d := 1) (by norm_num) le_rfl (by norm_num) le_rfl

/-- Cut the two return terms while retaining the original deposition, decay,
radial saturation, and isometric transport. -/
noncomputable def noReturn (U : E ≃ₗᵢ[ℝ] E) (s : Directional.Field E) : Directional.Field E :=
  mapField U.toLinearIsometry
    ⟨(evolve s).x, ball ((1/2 : ℝ) • s.y), ball ((1/2 : ℝ) • s.r)⟩

theorem noReturn_same_deposit (U : E ≃ₗᵢ[ℝ] E) (s : Directional.Field E) :
    (noReturn U s).x = (advance U s).x := rfl

private theorem noReturn_embed (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1) (s : State) :
    noReturn U (embed u s) = embed (U u) (noReceiverReturn s) := by
  apply Directional.Field.ext
  · change (evolve (liftState u (permute s))).x = _
    rw [evolve_lift u hu, step_permute]
    rfl
  · change U (ball ((1/2 : ℝ) • (s.x • u))) = clip (s.x / 2) • U u
    rw [smul_smul, ball_smul_unit u hu, U.map_smul]
    congr 2; ring
  · change U (ball ((1/2 : ℝ) • (s.y • u))) = clip (s.y / 2) • U u
    rw [smul_smul, ball_smul_unit u hu, U.map_smul]
    congr 2; ring

private theorem noReturn_embedded_iterate (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1)
    (s : State) (n : ℕ) :
    (noReturn U)^[n] (embed u s) = embed ((U : E → E)^[n] u) (noReceiverReturn^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, noReturn_embed U _ ((norm_iterate_isometry U u n).trans hu),
      Function.iterate_succ_apply' U, Function.iterate_succ_apply' noReceiverReturn]

private theorem noReturn_scalar_activities (n : ℕ) :
    (noReceiverReturn^[n] trained).x = (1/2 : ℝ)^n ∧
    (noReceiverReturn^[n] trained).y = (1/2 : ℝ)^n := by
  induction n with
  | zero => norm_num [trained]
  | succ n ih =>
    have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
    have hq : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Function.iterate_succ_apply']
    simp only [noReceiverReturn, ih.1, ih.2, and_self]
    rw [clip_of_mem (by linarith) (by linarith), pow_succ]
    ring

/-- After a return-path knockout the moving vector activities preserve their
directions relative to the control orbit and lose half their amplitude per step. -/
theorem noReturn_vectors (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1) (n : ℕ) :
    ((noReturn U)^[n] (org u)).y = (1/2 : ℝ)^n • ((U : E → E)^[n] u) ∧
    ((noReturn U)^[n] (org u)).r = (1/2 : ℝ)^n • ((U : E → E)^[n] u) := by
  have h := noReturn_embedded_iterate U u hu trained n
  rw [embed_trained] at h
  rw [h]
  simp [embed, liftState, permute, (noReturn_scalar_activities n).1, (noReturn_scalar_activities n).2]

theorem noReturn_vector_norms (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1) (n : ℕ) :
    ‖((noReturn U)^[n] (org u)).y‖ = (1/2 : ℝ)^n ∧
    ‖((noReturn U)^[n] (org u)).r‖ = (1/2 : ℝ)^n := by
  obtain ⟨hy, hr⟩ := noReturn_vectors U u hu n
  rw [hy, hr, norm_smul, norm_iterate_isometry, hu, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact ⟨rfl, rfl⟩

/-- The deposit also disappears after permanent disconnection, even though the
deposition reaction remains available on every step. -/
theorem noReturn_deposit_tends_to_zero (U : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1) :
    Filter.Tendsto (fun n : ℕ => ((noReturn U)^[n] (org u)).x) Filter.atTop (nhds 0) := by
  have he (n : ℕ) : ((noReturn U)^[n] (org u)).x = (noReceiverReturn^[n] trained).r := by
    rw [← embed_trained u, noReturn_embedded_iterate U u hu trained n]
    rfl
  simp only [he]
  exact no_return_receiver_tends_to_zero (by norm_num [trained]) (by norm_num [trained])
    (by norm_num [trained])

end Unification.DepositedFeedback
