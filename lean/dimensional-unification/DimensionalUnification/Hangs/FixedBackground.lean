import DimensionalUnification.Hangs.Cut
import DimensionalUnification.Hangs.Expanding

/-!
# Gravity needs a geometry that is read from the whole, not a stage

"Three-dimensional space and clocked time are the shadow of a higher-dimensional whole." (Ian Todd, 19 December 2026.) This file shows
what that premise does. Drop it, and let the geometry be a stage that the whole plays on. Everything else in `Cut` can still hold, and
there is no gravity.

* `fits`: any energy and any change of the limit go together. A view in its thermal state takes in the energy, and its entropy stays
  under the limit at every size of the change.
* `Spacetime.scale`: the same stage with `r` times the matter. The matter is still conserved, and the light rays, and so the areas,
  are the same.
* `one_matter`: on one geometry the vacuum can leave the least room for one amount of matter only. So the geometry must know the matter.
* `limit_without_gravity`: on a stage every view can be thermal at the Unruh temperature, take in the energy that crosses, and stay
  under `η × area`, while Einstein's equation fails for every `Λ`.

With the premise in, `WholeReadings` gets gravity: area and what is registered are two readings of one whole, so one constant ties
them, and Einstein's equation holds exactly when nothing is wasted. There "read from the whole" is made exact as "adds over
independent doings, and never falls when the whole's energy grows". `MostHeld` finds a limit of this kind in the prime modes. That the
area of a horizon is that limit is the premise, made exact.
-/

namespace DimensionalUnification.FixedBackground

open Filter Topology DimensionalUnification.S3 DimensionalUnification.Cut

noncomputable section

/-- The entropy of a view is at most the number of its levels. -/
theorem entropy_le_card {b : ThermalBath} (X : Change b) (x : ℝ) : X.entropy x ≤ Fintype.card X.B := by
  have h : ∀ i, -((X.view_herm x).eigenvalues i * Real.log ((X.view_herm x).eigenvalues i)) ≤ 1 := fun i => by
    have h0 : 0 ≤ (X.view_herm x).eigenvalues i := (seen_posSemidef _).eigenvalues_nonneg i
    have := Real.negMulLog_le_one_sub_self h0
    rw [Real.negMulLog] at this
    linarith
  rw [Change.entropy, Cut.entropy, ← Finset.sum_neg_distrib]
  exact (Finset.sum_le_sum fun i _ => h i).trans (by simp)

/-- **A limit alone ties nothing to anything.** Whatever energy `Q` comes in, and however the limit changes, some view that starts in
its thermal state takes in the energy and stays under the limit throughout. -/
theorem fits (b : ThermalBath) (Q A : ℝ) : ∃ (X : Change b) (cap : ℝ → ℝ),
    HasDerivAt X.energy Q 0 ∧ HasDerivAt cap A 0 ∧ ∀ x, X.entropy x < cap x := by
  obtain ⟨Y, hY⟩ := FirstLaw.exists_change b Q
  refine ⟨Change.ofSmall Y, fun x => Real.sin (A * x) + (Fintype.card (Change.ofSmall Y).B + 2), ?_, ?_, fun x => ?_⟩
  · rwa [Change.energy_ofSmall]
  · have h := (((hasDerivAt_id (0 : ℝ)).const_mul A).sin).add_const ((Fintype.card (Change.ofSmall Y).B : ℝ) + 2)
    simpa using h
  · linarith [entropy_le_card (Change.ofSmall Y) x, Real.neg_one_le_sin (A * x)]

end

end DimensionalUnification.FixedBackground

namespace DimensionalUnification.Geometry.Spacetime

open Matrix DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.Cut

noncomputable section

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- **The same stage, with `r` times the matter.** -/
def scale (r : ℝ) : Spacetime d where
  metric := S.metric
  frame := S.frame
  T := (C r : Scalar d) • S.T
  T_symm := S.T_symm.smul _
  conserved b := by rw [divTensor_const_smul, S.conserved, mul_zero]

/-- The areas do not notice. -/
theorem areaEntropy_scale (r : ℝ) (p k : Vec d) : (S.scale r).areaEntropy K p k = S.areaEntropy K p k := rfl

/-- The heat does. -/
theorem heatAcross_scale (r : ℝ) (p k : Vec d) : (S.scale r).heatAcross K p k = r * S.heatAcross K p k := by
  change (K.κ p * K.c) * (k ⬝ᵥ ((S.frame p).components ((C r : Scalar d) • S.T) *ᵥ k)) =
    r * ((K.κ p * K.c) * (k ⬝ᵥ ((S.frame p).components S.T *ᵥ k)))
  rw [PointFrame.components_smul, ev_C, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- **One geometry, one amount of matter.** If the vacuum leaves the least room at a horizon that heat crosses, it does not when the
matter is changed and the geometry is kept. -/
theorem one_matter {r : ℝ} (hr : r ≠ 1) {p k : Vec d} (hQ : S.heatAcross K p k ≠ 0)
    (h : Holds (S.bath K p) (S.heatAcross K p k) (S.areaEntropy K p k)) :
    ¬ Holds ((S.scale r).bath K p) ((S.scale r).heatAcross K p k) ((S.scale r).areaEntropy K p k) := fun h' => by
  rw [holds_iff] at h h'
  have e : ((S.scale r).bath K p).kT = (S.bath K p).kT := rfl
  rw [heatAcross_scale, areaEntropy_scale, e, ← h] at h'
  exact hr (mul_right_cancel₀ hQ (h'.trans (one_mul _).symm))

/-- **A world with everything but gravity.** Every horizon is a cut of one wave. What is seen is thermal at the Unruh temperature,
takes in the energy that crosses, and stays under `η × area` throughout. Einstein's equation fails, for every `Λ`. -/
theorem limit_without_gravity (hd : 3 ≤ d) : ∃ S : Spacetime d,
    (∀ p k, IsNull k → ∃ (X : Change (S.bath K p)) (cap : ℝ → ℝ), HasDerivAt X.energy (S.heatAcross K p k) 0 ∧
      HasDerivAt cap (S.areaEntropy K p k) 0 ∧ ∀ x, X.entropy x < cap x) ∧
    ¬ ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
      C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b := by
  have : NeZero d := ⟨by omega⟩
  set U := (Expanding.expanding d (Expanding.strength_pos K hd).ne').spacetime
  refine ⟨U.scale 2, fun p k _ => FixedBackground.fits _ _ _, fun h => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Vec d, IsNull k :=
    ⟨_, isNull_time_add_space (by omega) (i := ⟨1, by omega⟩) (by simp) (s := 1) (by norm_num)⟩
  have h1 := (U.einstein_iff_cut K hd).2 ⟨0, Expanding.einstein (Expanding.strength_pos K hd).ne' (Expanding.strength_sq K hd)⟩
  exact U.one_matter K (by norm_num) (Expanding.heat_pos K hd 0 k hk).ne' (h1 0 k hk)
    (((U.scale 2).einstein_iff_cut K hd).2 h 0 k hk)

end

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.FixedBackground.fits
#print axioms DimensionalUnification.Geometry.Spacetime.one_matter
#print axioms DimensionalUnification.Geometry.Spacetime.limit_without_gravity
