import Unification.DepositedFeedback.Transport
import Mathlib.Tactic.Module

namespace Unification.DepositedFeedback.Capture

open ReceiverOnset ReceiverOnset.Directional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Both bulk vectors are at full amplitude and have relative angle at most 60 degrees. -/
def Captured (s : Directional.Field E) : Prop :=
  s.x = 1 ∧ ‖s.y‖ = 1 ∧ ‖s.r‖ = 1 ∧ 1 / 2 ≤ inner ℝ s.y s.r

/-- The ratio of disagreement to agreement in the two bulk directions. -/
noncomputable def disagreement (s : Directional.Field E) : ℝ := ‖s.y - s.r‖ / ‖s.y + s.r‖

private noncomputable def mix (y r : E) : E := (1/2 : ℝ) • y + (4 : ℝ) • r

private noncomputable def unitize (v : E) : E := ‖v‖⁻¹ • v

private theorem mix_sq {y r : E} (hy : ‖y‖ = 1) (hr : ‖r‖ = 1) :
    ‖mix y r‖ ^ 2 = 65/4 + 4 * inner ℝ y r := by
  simp only [mix, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hy, hr,
    real_inner_smul_left, real_inner_smul_right]
  norm_num
  ring

private theorem mix_pair {y r : E} (hy : ‖y‖ = 1) (hr : ‖r‖ = 1) :
    inner ℝ (mix y r) (mix r y) = 4 + 65/4 * inner ℝ y r := by
  simp only [mix, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hy, hr, real_inner_comm r y]
  ring

private theorem unitize_norm {v : E} (hv : 0 < ‖v‖) : ‖unitize v‖ = 1 := by
  simp [unitize, norm_smul, hv.ne']

private theorem ball_scaled {v : E} {k : ℝ} (hk : 0 < k) (h : 1 ≤ k * ‖v‖) :
    ball (k • v) = unitize v := by
  have hnorm : 0 < ‖v‖ := by by_contra! hz; nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hz]
  rw [ball, norm_smul, Real.norm_eq_abs, abs_of_pos hk, max_eq_right h, unitize, smul_smul]
  congr 1
  field_simp

private theorem mix_facts {y r : E} (hy : ‖y‖ = 1) (hr : ‖r‖ = 1)
    (hcos : 1/2 ≤ inner ℝ y r) :
    2 ≤ ‖mix y r‖ ∧ ‖mix r y‖ = ‖mix y r‖ ∧
    1/2 ≤ inner ℝ (unitize (mix y r)) (unitize (mix r y)) := by
  have hsq := mix_sq hy hr
  have heq : ‖mix r y‖ = ‖mix y r‖ := by
    have hsq' := mix_sq hr hy
    rw [real_inner_comm y r] at hsq'
    nlinarith [norm_nonneg (mix y r), norm_nonneg (mix r y)]
  have hsize : 2 ≤ ‖mix y r‖ := by nlinarith [norm_nonneg (mix y r)]
  refine ⟨hsize, heq, ?_⟩
  simp only [unitize, real_inner_smul_left, real_inner_smul_right, heq, mix_pair hy hr]
  have hm : 0 < ‖mix y r‖ := by linarith
  field_simp
  nlinarith

/-- With full scalar feedback the new vector pair is a normalised reciprocal mixture.
A common amplitude loss of at most one half before this step does not affect its directions. -/
private theorem full_mix {y r : E} (hy : ‖y‖ = 1) (hr : ‖r‖ = 1)
    (hcos : 1/2 ≤ inner ℝ y r) {k : ℝ} (hk : 1/2 ≤ k) :
    evolve (⟨1, k • y, k • r⟩ : Directional.Field E) =
      ⟨1, unitize (mix y r), unitize (mix r y)⟩ := by
  obtain ⟨hsize, heq, _⟩ := mix_facts hy hr hcos
  have hkpos : 0 < k := by linarith
  have hlarge : 1 ≤ k * ‖mix y r‖ := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hsize)]
  have hk2 : (1/4 : ℝ) ≤ k*k := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (by linarith : 0 ≤ k+1/2)]
  apply Directional.Field.ext
  · apply clip_of_one_le
    dsimp
    rw [real_inner_smul_left, real_inner_smul_right]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sub_nonneg.mpr hcos)]
  · change ball ((1/2 : ℝ) • (k • y) + (4*(1:ℝ)) • (k • r)) = _
    convert ball_scaled hkpos hlarge using 2
    unfold mix; module
  · change ball ((1/2 : ℝ) • (k • r) + (4*(1:ℝ)) • (k • y)) = _
    rw [← heq] at hlarge
    convert ball_scaled hkpos hlarge using 2
    unfold mix; module

theorem evolves_captured {y r : E} (hy : ‖y‖ = 1) (hr : ‖r‖ = 1)
    (hcos : 1/2 ≤ inner ℝ y r) {k : ℝ} (hk : 1/2 ≤ k) :
    Captured (evolve (⟨1, k • y, k • r⟩ : Directional.Field E)) := by
  obtain ⟨hsize, heq, hinner⟩ := mix_facts hy hr hcos
  rw [full_mix hy hr hcos hk]
  exact ⟨rfl, unitize_norm (by linarith), unitize_norm (by linarith), hinner⟩

theorem blank_angle_capture {y r : E} (hy : ‖y‖ = 1) (hr : ‖r‖ = 1)
    (hcos : 1/2 ≤ inner ℝ y r) :
    Captured (evolve (evolve (⟨0,y,r⟩ : Directional.Field E))) := by
  have init : evolve (⟨0,y,r⟩ : Directional.Field E) = ⟨1, (1/2 : ℝ) • y, (1/2 : ℝ) • r⟩ := by
    apply Directional.Field.ext
    · apply clip_of_one_le; dsimp; linarith
    · norm_num [evolve, ball, norm_smul, hy]
    · norm_num [evolve, ball, norm_smul, hr]
  rw [init]
  exact evolves_captured hy hr hcos le_rfl

theorem captured_invariant {s : Directional.Field E} (hs : Captured s) : Captured (evolve s) := by
  obtain ⟨x,y,r⟩ := s
  obtain ⟨rfl, hy, hr, hcos⟩ := hs
  simpa using (evolves_captured hy hr hcos (k:=1) (by norm_num))

/-- The ratio of the two half-angle coordinates contracts strictly after capture. -/
theorem disagreement_step {s : Directional.Field E} (hs : Captured s) :
    disagreement (evolve s) = (7/9) * disagreement s := by
  obtain ⟨x,y,r⟩ := s
  obtain ⟨rfl, hy, hr, hcos⟩ := hs
  have hm := (mix_facts hy hr hcos).1
  have heq := (mix_facts hy hr hcos).2.1
  have hstep := full_mix hy hr hcos (k:=1) (by norm_num)
  simp only [one_smul] at hstep
  rw [hstep]
  dsimp only [disagreement, unitize]
  rw [heq, ← smul_sub, ← smul_add]
  have hsub : mix y r - mix r y = (-7/2 : ℝ) • (y-r) := by unfold mix; module
  have hadd : mix y r + mix r y = (9/2 : ℝ) • (y+r) := by unfold mix; module
  rw [hsub, hadd]
  simp only [norm_smul, Real.norm_eq_abs]
  norm_num
  have hm0 : ‖mix y r‖ ≠ 0 := by linarith
  have hsum : ‖y+r‖ ≠ 0 := by
    have h := norm_add_sq_real y r
    rw [hy, hr] at h
    intro hz; rw [hz] at h; linarith
  field_simp

/-- Any number of updates retains the deposit. The angular disagreement admits
a closed decay law, including for genuinely different initial directions. -/
theorem captured_iterate {s : Directional.Field E} (hs : Captured s) (n : ℕ) :
    Captured (evolve^[n] s) ∧ disagreement (evolve^[n] s) = (7/9 : ℝ)^n * disagreement s := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    rw [Function.iterate_succ_apply', disagreement_step ih.1, ih.2, pow_succ]
    exact ⟨captured_invariant ih.1, by ring⟩

private theorem mix_bounds {y r : E} (hy : ‖y‖ ≤ 1) (hr : ‖r‖ ≤ 1)
    (hc : 3/4 ≤ inner ℝ y r) : 2 ≤ ‖mix y r‖ ∧ ‖mix y r‖ ≤ 9/2 := by
  have hsq : ‖mix y r‖ ^ 2 =
      (1/4) * ‖y‖ ^ 2 + 4 * inner ℝ y r + 16 * ‖r‖ ^ 2 := by
    simp only [mix, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right]
    norm_num
    ring
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hsep := norm_sub_sq_real y r
  have hsize : 2 ≤ ‖mix y r‖ := by
    nlinarith [sq_nonneg ‖y-r‖, sq_nonneg ‖y‖, norm_nonneg (mix y r)]
  have hup := norm_add_le ((1/2 : ℝ) • y) ((4 : ℝ) • r)
  simp only [norm_smul, Real.norm_eq_abs] at hup
  norm_num at hup
  exact ⟨hsize, by unfold mix; linarith⟩

private theorem half_ball {y : E} (hy : ‖y‖ ≤ 1) : ball ((1/2 : ℝ) • y) = (1/2 : ℝ) • y := by
  have h : ‖(1/2 : ℝ) • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  rw [ball, max_eq_left h, inv_one, one_smul]

/-- On the blank-deposit face, lengths may differ and the vectors may be
nonparallel. The strict inequalities describe an open set in that face. -/
theorem blank_bulk_capture {y r : E} (hy : ‖y‖ ≤ 1) (hr : ‖r‖ ≤ 1)
    (hc : 3/4 ≤ inner ℝ y r) :
    Captured (evolve (evolve (⟨0,y,r⟩ : Directional.Field E))) := by
  have hc' : 3/4 ≤ inner ℝ r y := (real_inner_comm r y) ▸ hc
  obtain ⟨hyl,hyu⟩ := mix_bounds hy hr hc
  obtain ⟨hrl,hru⟩ := mix_bounds hr hy hc'
  have hin : inner ℝ (mix y r) (mix r y) =
      2 * (‖y‖^2 + ‖r‖^2) + 65/4 * inner ℝ y r := by
    simp only [mix, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm r y]
    ring
  have init : evolve (⟨0,y,r⟩ : Directional.Field E) = ⟨1, (1/2 : ℝ) • y, (1/2 : ℝ) • r⟩ := by
    apply Directional.Field.ext
    · apply clip_of_one_le; dsimp; linarith
    · simp only [evolve, mul_zero, zero_smul, add_zero, half_ball hy]
    · simp only [evolve, mul_zero, zero_smul, add_zero, half_ball hr]
  have rotate : evolve (⟨1,(1/2 : ℝ) • y,(1/2 : ℝ) • r⟩ : Directional.Field E) =
      ⟨1, unitize (mix y r), unitize (mix r y)⟩ := by
    apply Directional.Field.ext
    · apply clip_of_one_le; dsimp; rw [real_inner_smul_left,real_inner_smul_right]; linarith
    · change ball ((1/2 : ℝ) • ((1/2 : ℝ) • y) + (4*(1:ℝ)) • ((1/2 : ℝ) • r)) = _
      convert ball_scaled (v:=mix y r) (k:=1/2) (by norm_num) (by linarith) using 2
      unfold mix; module
    · change ball ((1/2 : ℝ) • ((1/2 : ℝ) • r) + (4*(1:ℝ)) • ((1/2 : ℝ) • y)) = _
      convert ball_scaled (v:=mix r y) (k:=1/2) (by norm_num) (by linarith) using 2
      unfold mix; module
  rw [init, rotate]
  refine ⟨rfl, unitize_norm (by linarith), unitize_norm (by linarith), ?_⟩
  dsimp only
  simp only [unitize, real_inner_smul_left, real_inner_smul_right, hin]
  have hposy : 0 < ‖mix y r‖ := by linarith
  have hposr : 0 < ‖mix r y‖ := by linarith
  have hprod := mul_le_mul hyu hru (norm_nonneg (mix r y)) (by norm_num : (0:ℝ) ≤ 9/2)
  field_simp
  nlinarith [sq_nonneg ‖y‖, sq_nonneg ‖r‖]

private theorem map_captured (U : E ≃ₗᵢ[ℝ] E) {s : Directional.Field E} (hs : Captured s) :
    Captured (mapField U.toLinearIsometry s) := by
  simpa [Captured, mapField, U.toLinearIsometry.inner_map_map] using hs

private theorem map_disagreement (U : E ≃ₗᵢ[ℝ] E) (s : Directional.Field E) :
    disagreement (mapField U.toLinearIsometry s) = disagreement s := by
  change ‖U s.y - U s.r‖ / ‖U s.y + U s.r‖ = ‖s.y - s.r‖ / ‖s.y + s.r‖
  rw [← U.map_sub, ← U.map_add, U.norm_map, U.norm_map]

/-- Adding a fixed isometry preserves acquisition for the full open cone on
the blank-deposit face. Bulk motion need not stop when the scalar settles. -/
theorem transported_blank_capture (U : E ≃ₗᵢ[ℝ] E) {y r : E}
    (hy : ‖y‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hc : 3/4 ≤ inner ℝ y r) :
    Captured ((advance U)^[2] (⟨0,y,r⟩ : Directional.Field E)) := by
  rw [advance_iterate]
  exact map_captured U (map_captured U (blank_bulk_capture hy hr hc))

/-- The same angular contraction holds in the moving frame under every such
transport. Norm and deposit persistence follow along the actual moving orbit. -/
theorem transported_capture_persists (U : E ≃ₗᵢ[ℝ] E) {s : Directional.Field E}
    (hs : Captured s) (n : ℕ) :
    Captured ((advance U)^[n] s) ∧
    disagreement ((advance U)^[n] s) = (7/9 : ℝ)^n * disagreement s := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨map_captured U (captured_invariant ih.1), ?_⟩
    rw [advance, map_disagreement, disagreement_step ih.1, ih.2, pow_succ]
    ring

end Unification.DepositedFeedback.Capture
