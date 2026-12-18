import Unification.HilbertHydrodynamics.ShearDrag
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.LHopital

/-!
# Motion across a blind plane

The gap is the difference of two possible velocity readings along the *same*
path. The sensor gets only one reading per trial. Its position need not
encode the sign. An exact continuous factorization isolates the effect of
transverse displacement, even for a slider released from rest.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Real Filter Set
open scoped Topology

def contrast (m : ℕ) (b : ℝ) (Y Z : ℝ → ℝ) (t : ℝ) :=
  carried (4*m) b 1 t (Y t) (Z t) - carried (4*m) b (-1) t (Y t) (Z t)

def gain (m : ℕ) (b : ℝ) (Y Z : ℝ → ℝ) (t : ℝ) :=
  let x := 4 * (m : ℝ) * (Z t - π/4)
  32 * m * sin (Y t - t * drift b (Z t) + 4 * Z t + x) * sinc x

theorem factor_contrast (m : ℕ) (b : ℝ) (Y Z : ℝ → ℝ) (t : ℝ) :
    contrast m b Y Z t = gain m b Y Z t * (Z t - π/4) := by
  let A := Y t - t * drift b (Z t) + 4 * Z t
  let x := 4 * (m : ℝ) * (Z t - π/4)
  have hp : Y t - t * drift b (Z t) + (4 + 2 * ((↑(4*m : ℕ)) : ℝ)) * Z t =
      (A + 2*x) + m * (2 * π) := by unfold A x; push_cast; ring
  have hs : sinc x * x = sin x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
  calc
    _ = 4 * (cos A - cos (A + 2*x)) := by
      unfold contrast carried profile
      rw [hp, cos_add_nat_mul_two_pi]
      unfold A
      ring
    _ = 8 * sin (A + x) * (sinc x * x) := by
      rw [hs, cos_sub_cos, show (A + (A + 2*x))/2 = A + x by ring,
        show (A - (A + 2*x))/2 = -x by ring, sin_neg]
      ring
    _ = _ := by unfold gain A x; ring

theorem blind_plane (m : ℕ) (b : ℝ) (Y : ℝ → ℝ) (t : ℝ) :
    contrast m b Y (fun _ => π/4) t = 0 := by
  rw [factor_contrast, sub_self, mul_zero]

theorem gain_limit (m : ℕ) (b : ℝ) {Y Z : ℝ → ℝ}
    (hy : Y 0 = -π/2) (hz : Z 0 = π/4)
    (cy : ContinuousAt Y 0) (cz : ContinuousAt Z 0) :
    Tendsto (gain m b Y Z) (𝓝 0) (𝓝 (32 * (m : ℝ))) := by
  have hc : ContinuousAt (gain m b Y Z) 0 := by
    unfold gain drift
    have cx : ContinuousAt (fun t => 4 * (m : ℝ) * (Z t - π/4)) 0 := by fun_prop
    have ca : ContinuousAt (fun t => Y t - t * (-2 * b * sin (2 * Z t)) +
        4 * Z t + 4 * m * (Z t - π/4)) 0 := by fun_prop
    exact ((continuousAt_const (y := (32 * (m : ℝ)))).mul (continuous_sin.continuousAt.comp ca)).mul (continuous_sinc.continuousAt.comp cx)
  have h0 : gain m b Y Z 0 = 32 * (m : ℝ) := by
    simp [gain, hy, hz, show -π/2 + 4 * (π/4) = π/2 by ring]
  exact h0 ▸ hc.tendsto

/-- Motion within the plane cancels, whatever the tangential speed.
Only continuity of the tangential coordinate at zero is required. -/
theorem contrast_deriv (m : ℕ) (b : ℝ) {Y Z : ℝ → ℝ} {w : ℝ}
    (hy : Y 0 = -π/2) (hz : Z 0 = π/4)
    (cy : ContinuousAt Y 0) (dz : HasDerivAt Z w 0) :
    HasDerivAt (contrast m b Y Z) (32 * m * w) 0 := by
  have hc := gain_limit m b hy hz cy dz.continuousAt
  rw [hasDerivAt_iff_tendsto_slope] at dz ⊢
  refine ((hc.mono_left nhdsWithin_le_nhds).mul dz).congr' ?_
  filter_upwards with t
  simp only [slope_def_field, factor_contrast, hz, sub_self, mul_zero, sub_zero, mul_div_assoc]

theorem passive_slope (m : ℕ) (b : ℝ) :
    HasDerivAt (contrast m b (railY b) (railZ b)) (-32 * m * b) 0 := by
  have h := contrast_deriv m b (railY_zero b) (railZ_zero b)
    (railY_deriv b 0).continuousAt (railZ_deriv b 0)
  rw [railZ_zero, drift, show 2 * (π/4) = π/2 by ring, sin_pi_div_two] at h
  convert h using 1
  ring

theorem passive_separates {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), contrast m b (railY b) (railZ b) t < 0 := by
  have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp (passive_slope m b)).2
  have hn : -32 * (m : ℝ) * b < 0 := by
    rw [neg_mul, neg_mul]
    exact neg_neg_of_pos (by positivity)
  filter_upwards [hd.eventually (Iio_mem_nhds hn), self_mem_nhdsWithin] with t ht ha
  change _root_.slope (contrast m b (railY b) (railZ b)) 0 t < 0 at ht
  rw [slope_def_field, factor_contrast m b _ _ 0, railZ_zero, sub_self, mul_zero,
    sub_zero, sub_zero] at ht
  simpa only [zero_mul] using (div_lt_iff₀ (show 0 < t from ha)).mp ht

def guide (Z : ℝ → ℝ) (t : ℝ) := -π/2 + (Z t - π/4)

/-- Initial inertia delays the reading. The restoring frequency does not
enter the leading term because the spring starts at equilibrium. -/
theorem drag_reading (m : ℕ) {b γ ω : ℝ} {Z v : ℝ → ℝ}
    (h : DragSolution b γ ω Z v) :
    HasDerivAt (contrast m b (guide Z) Z) 0 0 ∧
    Tendsto (fun t => contrast m b (guide Z) Z t / t^2) (𝓝[>] (0 : ℝ))
      (𝓝 (-16 * m * γ * b)) := by
  obtain ⟨hz, hv⟩ := drag_start h
  have hy : guide Z 0 = -π/2 := by simp [guide, h.1]
  have cy : ContinuousAt (guide Z) 0 := by
    exact continuousAt_const.add (hz.continuousAt.sub continuousAt_const)
  refine ⟨by simpa using contrast_deriv m b hy h.1 cy hz, ?_⟩
  have hq : Tendsto (fun t => (Z t - π/4) / t^2) (𝓝[>] (0 : ℝ)) (𝓝 (-γ * b / 2)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f' := v) (g' := fun t => 2*t)
    · filter_upwards [h.2.2.filter_mono nhdsWithin_le_nhds] with t ht
      exact ht.1.sub_const _
    · filter_upwards with t
      have h2 := (hasDerivAt_id' t).pow 2
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h2
      exact h2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero two_ne_zero (ne_of_gt (show 0 < t from ht))
    · have h0 : ContinuousAt (fun t => Z t - π/4) 0 := hz.continuousAt.sub continuousAt_const
      have ht := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simp only [h.1, sub_self] at ht
      exact ht
    · have h0 : ContinuousAt (fun t : ℝ => t^2) 0 := by fun_prop
      have ht := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at ht
      exact ht
    · have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp hv).2
      refine (hd.div_const 2).congr' ?_
      filter_upwards with t
      rw [slope_def_field, h.2.1, sub_zero, sub_zero, div_div]
      ring
  have hg := (gain_limit m b hy h.1 cy hz.continuousAt).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [show -16 * (m : ℝ) * γ * b = 32 * m * (-γ * b / 2) by ring]
  refine (hg.mul hq).congr' ?_
  filter_upwards with t
  rw [factor_contrast, mul_div_assoc]

theorem drag_separates {m : ℕ} (hm : 0 < m) {b γ ω : ℝ} {Z v : ℝ → ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (h : DragSolution b γ ω Z v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), contrast m b (guide Z) Z t < 0 := by
  have hn : -16 * (m : ℝ) * γ * b < 0 := by
    rw [neg_mul, neg_mul, neg_mul]
    exact neg_neg_of_pos (by positivity)
  filter_upwards [(drag_reading m h).2.eventually (Iio_mem_nhds hn),
    self_mem_nhdsWithin] with t ht ha
  change contrast m b (guide Z) Z t / t^2 < 0 at ht
  have ht0 : 0 < t := ha
  simpa only [zero_mul] using (div_lt_iff₀ (show 0 < t^2 by positivity)).mp ht

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.factor_contrast
#print axioms HilbertSpine.ShearSector.blind_plane
#print axioms HilbertSpine.ShearSector.gain_limit
#print axioms HilbertSpine.ShearSector.contrast_deriv
#print axioms HilbertSpine.ShearSector.passive_slope
#print axioms HilbertSpine.ShearSector.passive_separates
#print axioms HilbertSpine.ShearSector.drag_reading
#print axioms HilbertSpine.ShearSector.drag_separates
