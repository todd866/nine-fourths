import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Unification.CodeShadow
import Unification.ReceiverOnset.Asynchronous
import Unification.ReceiverOnset.Controls
import Unification.ReceiverOnset.Directional

/-!
# A receiver that forms under reciprocal interactions

The signal and its receiving direction share a symmetric local law. Directional
formation, turnover, readout after a neutral interval, descent along a lineage
and ablations use this same law or stated interventions. The resulting rank-one
input channel fits the code-layer interface. See `docs/RECEIVER_ONSET.md`.
-/

namespace Unification.ReceiverOnset.Directional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual influence of the remote mode on the local carrier, before clipping. -/
noncomputable def influence (r : E) : E →ₗ[ℝ] ℝ := (4 : ℝ) • (innerₛₗ ℝ r)

theorem influence_apply (r q : E) : influence r q = 4 * inner ℝ r q := rfl

theorem evolve_uses_influence (s : Field E) :
    (evolve s).x = clip (s.x / 2 + influence s.r s.y) := by
  rw [influence_apply, real_inner_comm]
  rfl

theorem acquired_influence_onto {u : E} (hu : ‖u‖ = 1) :
    Function.Surjective (influence u) := by
  intro z
  refine ⟨(z / 4) • u, ?_⟩
  rw [influence_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

/-- A formed unit receiver supplies a scalar code layer in the existing proof spine. -/
noncomputable def modeLayer {u : E} (hu : ‖u‖ = 1) : CodeShadow.CodeLayer E ℝ 1 :=
  .ofLinearSurjection (influence u) (acquired_influence_onto hu) (by simp)

theorem influence_zero : influence (0 : E) = 0 := by
  ext q
  simp [influence_apply]

/-- From a neutral contact the formed field acquires a one-dimensional linear
input channel. The full bounded response clips this channel after adding local activity. -/
theorem formed_channel_cells (u : E) (hu : ‖u‖ = 1) {x y : ℝ}
    (hx : 3 / 4 ≤ x) (hx' : x ≤ 1) (hy : 3 / 4 ≤ y) (hy' : y ≤ 1) :
    CodeShadow.cellsWritten (influence (liftState u (blank x y)).r) = 0 ∧
    CodeShadow.cellsWritten (influence (evolve (evolve (liftState u (blank x y)))).r) = 1 := by
  constructor
  · have hr : (liftState u (blank x y)).r = 0 := zero_smul ℝ u
    rw [hr, influence_zero]
    simp [CodeShadow.cellsWritten]
  · rw [form_direction u hu hx hx' hy hy']
    have hr : (liftState u trained).r = u := one_smul ℝ u
    rw [hr]
    exact CodeShadow.shadow_direct_cells (modeLayer hu)

end Unification.ReceiverOnset.Directional

#print axioms Unification.ReceiverOnset.Directional.acquired_influence_onto
#print axioms Unification.ReceiverOnset.Directional.formed_channel_cells

/-! ## A blank contact exposed to two moving phases

The two activities receive the same intensity each tick. The contact itself
receives no input. No angular cutoff or exposure window is part of the update.
The gain, clipping, common port and sampling interval are model assumptions.
The separate-channel control preserves the individual unit amplitudes.
-/

namespace Unification.ReceiverOnset.Basin

private theorem posLE_iff {a b : State} : PosLE a b ↔
    (0 ≤ a.x ∧ a.x ≤ b.x) ∧ (0 ≤ a.y ∧ a.y ≤ b.y) ∧ (0 ≤ a.r ∧ a.r ≤ b.r) :=
  ⟨fun h => ⟨⟨h.x0, h.xle⟩, ⟨h.y0, h.yle⟩, ⟨h.r0, h.rle⟩⟩,
   fun h => ⟨h.1.1, h.2.1.1, h.2.2.1, h.1.2, h.2.1.2, h.2.2.2⟩⟩

private theorem capped (z : ℝ) : clip z ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

noncomputable def expose (s : State) (I : ℝ) : State :=
  ⟨clip ((step s).x + I), clip ((step s).y + I), (step s).r⟩

theorem expose_trained {I : ℝ} (h : 0 ≤ I) : expose trained I = trained := by
  unfold expose
  rw [trained_fixed]
  apply State.ext <;> dsimp [trained]
  · exact clip_of_one_le (by linarith)
  · exact clip_of_one_le (by linarith)

private theorem drive_mono {a b p q : ℝ} (z : 0 ≤ a ∧ a ≤ b) (hp : 0 ≤ p) (h : p ≤ q) :
    0 ≤ clip (a + p) ∧ clip (a + p) ≤ clip (b + q) := by
  unfold clip
  exact ⟨(le_min (by norm_num) (add_nonneg z.1 hp)).trans (le_max_right _ _),
    max_le_max le_rfl (min_le_min le_rfl (add_le_add z.2 h))⟩

private theorem expose_mono {s t : State} {p q : ℝ} (h : PosLE s t)
    (hp : 0 ≤ p) (hpq : p ≤ q) : PosLE (expose s p) (expose t q) := by
  have x := drive_mono (activation_monotone h.x0 h.y0 h.r0 h.xle h.yle h.rle) hp hpq
  have y := drive_mono (activation_monotone h.y0 h.x0 h.r0 h.yle h.xle h.rle) hp hpq
  have r := activation_monotone h.r0 h.x0 h.y0 h.rle h.xle h.yle
  exact ⟨x.1, y.1, r.1, x.2, y.2, r.2⟩

private noncomputable def quiet : State := ⟨1/16,1/16,1/32⟩

theorem weak_stream (s : ℕ → State) (I : ℕ → ℝ)
    (h0 : s 0 = blank 0 0) (hs : ∀ t, s (t+1) = expose (s t) (I t))
    (hw : ∀ t, 0 ≤ I t ∧ I t ≤ 3/128) (k : ℕ) :
    (s k).x ≤ 1/16 ∧ (s k).y ≤ 1/16 ∧ (s k).r ≤ 1/32 := by
  have stay : ∀ n, PosLE (s n) quiet := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num [posLE_iff, blank, quiet]
    | succ n ih =>
      rw [hs]
      exact PosLE.trans (expose_mono ih (hw n).1 (hw n).2)
        (show PosLE (expose quiet (3/128)) quiet by
          norm_num [posLE_iff, expose, step, quiet, clip, max_def, min_def])
  exact ⟨(stay k).xle, (stay k).yle, (stay k).rle⟩

private noncomputable def floorState (x r : ℝ) : State := ⟨x/1000, x/1000, r/1000⟩

private theorem grow (s : ℕ → State) (I : ℕ → ℝ)
    (hs : ∀ t, s (t+1) = expose (s t) (I t)) (t : ℕ) (x r : ℝ) {a b : ℝ}
    (prior : PosLE (floorState a b) (s t)) (power : 3/100 ≤ I t)
    (cert : PosLE (floorState x r) (expose (floorState a b) (3/100))) :
    PosLE (floorState x r) (s (t+1)) := by
  rw [hs]
  exact PosLE.trans cert (expose_mono prior (by norm_num) power)

set_option maxHeartbeats 1200000 in
/-- A sufficient consecutive exposure window, from any nonnegative initial state. -/
theorem strong_window (s : ℕ → State) (I : ℕ → ℝ)
    (h0 : 0 ≤ (s 0).x ∧ 0 ≤ (s 0).y ∧ 0 ≤ (s 0).r)
    (hs : ∀ t, s (t+1) = expose (s t) (I t))
    (hw : ∀ t < 27, 3/100 ≤ I t) : s 27 = trained := by
  have h0' : PosLE (floorState 0 0) (s 0) := by
    norm_num [posLE_iff, floorState, h0.1, h0.2.1, h0.2.2]
  have h1 := grow s I hs 0 30 0 h0' (hw 0 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h2 := grow s I hs 1 45 3 h1 (hw 1 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h3 := grow s I hs 2 52 9 h2 (hw 2 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h4 := grow s I hs 3 57 14 h3 (hw 3 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h5 := grow s I hs 4 61 19 h4 (hw 4 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h6 := grow s I hs 5 64 23 h5 (hw 5 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h7 := grow s I hs 6 67 27 h6 (hw 6 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h8 := grow s I hs 7 70 30 h7 (hw 7 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h9 := grow s I hs 8 73 34 h8 (hw 8 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h10 := grow s I hs 9 75 38 h9 (hw 9 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h11 := grow s I hs 10 78 41 h10 (hw 10 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h12 := grow s I hs 11 81 44 h11 (hw 11 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h13 := grow s I hs 12 84 48 h12 (hw 12 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h14 := grow s I hs 13 88 52 h13 (hw 13 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h15 := grow s I hs 14 92 56 h14 (hw 14 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h16 := grow s I hs 15 96 61 h15 (hw 15 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h17 := grow s I hs 16 101 66 h16 (hw 16 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h18 := grow s I hs 17 106 73 h17 (hw 17 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h19 := grow s I hs 18 113 80 h18 (hw 18 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h20 := grow s I hs 19 122 91 h19 (hw 19 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h21 := grow s I hs 20 135 104 h20 (hw 20 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h22 := grow s I hs 21 153 124 h21 (hw 21 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h23 := grow s I hs 22 181 155 h22 (hw 22 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h24 := grow s I hs 23 232 208 h23 (hw 23 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h25 := grow s I hs 24 339 319 h24 (hw 24 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h26 := grow s I hs 25 631 618 h25 (hw 25 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have h27 := grow s I hs 26 1000 1000 h26 (hw 26 (by decide))
    (by norm_num [posLE_iff, floorState, expose, step, clip, max_def, min_def])
  have bounds : PosLE trained (s 27) := by
    simpa [floorState, trained] using h27
  rw [show s 27 = expose (s 26) (I 26) from hs 26] at bounds ⊢
  apply State.ext
  · exact le_antisymm (capped _) bounds.xle
  · exact le_antisymm (capped _) bounds.yle
  · exact le_antisymm (capped _) bounds.rle


/-- A blank start, no hand-picked initial phase, and a persistent effect
after any sufficiently bright interval, even when power later goes to zero. -/
theorem retained_after_window (s : ℕ → State) (I : ℕ → ℝ)
    (h0 : s 0 = blank 0 0) (hs : ∀ t, s (t+1) = expose (s t) (I t))
    (hi : ∀ t, 0 ≤ I t) (start : ℕ) (hw : ∀ t < 27, 3/100 ≤ I (start + t)) (k : ℕ) :
    s (start + 27 + k) = trained := by
  have pos : ∀ t, PosLE (blank 0 0) (s t) := by
    intro t
    induction t with
    | zero => rw [h0]; norm_num [posLE_iff, blank]
    | succ t ih =>
      rw [hs]
      exact PosLE.trans
        (show PosLE (blank 0 0) (expose (blank 0 0) 0) by
          norm_num [posLE_iff, blank, expose, step, clip, max_def, min_def])
        (expose_mono ih le_rfl (hi t))
  induction k with
  | zero =>
    have hp := pos start
    exact strong_window (fun i => s (start + i)) (fun i => I (start + i))
      ⟨hp.xle, hp.yle, hp.rle⟩ (fun i => hs (start + i)) hw
  | succ k ih =>
    exact (hs (start + 27 + k)).trans (by rw [ih, expose_trained (hi _)])


/-- Relative advance of the log 3 and log 2 clocks in one sixteenth of a time unit. -/
noncomputable def advance23 : ℝ := (Real.log 3 - Real.log 2) / 16

private theorem clock_window (φ : ℝ) :
    ∃ k : ℕ, ∀ i : ℕ, i < 27 → 2/3 ≤ Real.cos (φ + (↑(k+i) : ℝ) * advance23) := by
  have hlog : Real.log 3 - Real.log 2 = Real.log (3/2) :=
    (Real.log_div (by norm_num) (by norm_num)).symm
  have hd : 0 < advance23 := by
    unfold advance23
    rw [hlog]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hd' : advance23 ≤ 1/32 := by
    unfold advance23
    rw [hlog]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3/2 by norm_num)]
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ := exists_nat_gt ((φ + Real.pi/4) / (2*Real.pi))
  have hm' := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hm
  let t := (m * (2*Real.pi) - Real.pi/4 - φ) / advance23
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  let k := ⌈t⌉₊
  have hlo : (m : ℝ) * (2*Real.pi) - Real.pi/4 - φ ≤ k * advance23 :=
    (div_le_iff₀ hd).mp (Nat.le_ceil t)
  have hhi : ((k : ℝ) - 1) * advance23 < (m : ℝ) * (2*Real.pi) - Real.pi/4 - φ :=
    (lt_div_iff₀ hd).mp (show (k : ℝ) - 1 < t by
      have h : (k : ℝ) < t+1 := Nat.ceil_lt_add_one ht
      linarith)
  refine ⟨k, fun i hi => ?_⟩
  have hi' : (i : ℝ) ≤ 26 := by exact_mod_cast (show i ≤ 26 from Nat.le_of_lt_succ hi)
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hwin : |φ + (↑(k+i) : ℝ) * advance23 - m * (2*Real.pi)| ≤ Real.pi/4 := by
    rw [Nat.cast_add, add_mul, abs_le]
    constructor
    · linarith [mul_nonneg hi0 hd.le]
    · linarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right hi' hd.le]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith : Real.pi/4 ≤ Real.pi) hwin
  rw [Real.cos_pi_div_four, Real.cos_abs, Real.cos_sub_nat_mul_two_pi] at hcos
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def power (z : E) : ℝ := ‖z‖ ^ 2 / 100

/-- The oscillators enter one common port. The input angle is fixed by the
clock law. The time of the write is a conclusion. The small residual can vary arbitrarily in the full space. -/
theorem clocks_write (u v w : ℕ → E) (φ : ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (hw : ∀ i, ‖w i‖ ≤ 1/16)
    (angle : ∀ i, inner ℝ (u i) (v i) = Real.cos (φ + (i : ℝ)*advance23))
    (s : ℕ → State) (h0 : s 0 = blank 0 0)
    (hs : ∀ t, s (t+1) = expose (s t) (power (u t + v t + w t))) :
    ∃ k, ∀ j : ℕ, s (k+j) = trained := by
  obtain ⟨k, hk⟩ := clock_window φ
  refine ⟨k + 27, fun j => retained_after_window s
    (fun t => power (u t + v t + w t)) h0 hs (fun t => by unfold power; positivity) k ?_ j⟩
  intro i hi
  have hsq := norm_add_sq_real (u (k+i)) (v (k+i))
  rw [hu, hv, angle] at hsq
  have hstrong : 9/5 ≤ ‖u (k+i) + v (k+i)‖ := by
    nlinarith [hk i hi, norm_nonneg (u (k+i) + v (k+i))]
  have htri := norm_add_le (u (k+i) + v (k+i) + w (k+i)) (-w (k+i))
  rw [add_neg_cancel_right, norm_neg] at htri
  have ht : 9/5 - 1/16 ≤ ‖u (k+i) + v (k+i) + w (k+i)‖ := by linarith [hw (k+i)]
  unfold power
  nlinarith

end

section
variable {E : Type*} [NormedAddCommGroup E]

/-- Removing one clock or placing the unit inputs on orthogonal channels
keeps the signal power before residuals at most two. -/
theorem separate_quiet (z w : ℕ → E)
    (hz : ∀ i, ‖z i‖ ^ 2 ≤ 2) (hw : ∀ i, ‖w i‖ ≤ 1/16)
    (s : ℕ → State) (h0 : s 0 = blank 0 0)
    (hs : ∀ t, s (t+1) = expose (s t) (power (z t + w t))) (k : ℕ) :
    (s k).r ≤ 1/32 := by
  have bound (i : ℕ) : 0 ≤ power (z i + w i) ∧ power (z i + w i) ≤ 3/128 := by
    have hz' : ‖z i‖ ≤ 23/16 := by nlinarith [hz i]
    have hsum : ‖z i + w i‖ ≤ 3/2 := by linarith [norm_add_le (z i) (w i), hw i]
    unfold power
    exact ⟨by positivity, by nlinarith [norm_nonneg (z i + w i)]⟩
  exact (weak_stream s (fun i => power (z i + w i)) h0 hs bound k).2.2
end

end Unification.ReceiverOnset.Basin

#print axioms Unification.ReceiverOnset.Basin.expose_trained
#print axioms Unification.ReceiverOnset.Basin.weak_stream
#print axioms Unification.ReceiverOnset.Basin.strong_window
#print axioms Unification.ReceiverOnset.Basin.retained_after_window
#print axioms Unification.ReceiverOnset.Basin.clocks_write
#print axioms Unification.ReceiverOnset.Basin.separate_quiet
