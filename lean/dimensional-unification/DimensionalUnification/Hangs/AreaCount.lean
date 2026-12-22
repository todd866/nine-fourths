import DimensionalUnification.Hangs.Focusing

/-!
# Why area, and why heat and area share a factor

The core assumes that entropy at a horizon goes by `η` times area, and that the heat and the area change of a
crossing carry the same factor `c`. This file says where both come from.

**Area.** `Capacity` is the most entropy that a view cut along each part of a small patch of horizon can have. It is a limit, not a
tally: nothing has to be registered there, and the limit need not be reached. It adds over separate parts, it is finite on bounded
parts, it is not zero, and no place on the patch is special. `eq_area`: any such limit is `η` times area, for one `η > 0`. Nothing
about area is put in. `after_transport`: when the rays carry the patch along with expansion `θ`, the limit changes at the rate `θ`
times itself.

**The factor.** Let the rays reach a point `p` with no expansion there, and take the piece of horizon within the distance `ℓ`
before `p`.
* `heat_of_patch`: the boost energy that flows through it is `κ T_ab k^a k^b ℓ²/2` to leading order, because the boost vanishes at
  `p` and grows in proportion to the distance from it.
* `area_of_patch`: the area changes by `R_ab k^a k^b ℓ²/2` to leading order, because the expansion does the same.

So `c` is the weight `ℓ²/2` of the patch, and it is the same in both for one reason: each is the integral of something that
vanishes at `p`.
-/

namespace DimensionalUnification.Geometry

open MeasureTheory Filter Topology Matrix DimensionalUnification.S6
open scoped ContDiff

noncomputable section

/-! ## 1. A limit that adds and has no special place is area -/

/-- The most entropy that a view cut along each part of a small patch of horizon can have. The patch has `n` directions across it. -/
structure Capacity (n : ℕ) where
  /-- It adds over separate parts: it is a measure. -/
  most : Measure (EuclideanSpace ℝ (Fin n))
  finite : IsFiniteMeasureOnCompacts most
  /-- No place on the patch is special. -/
  even : most.IsAddLeftInvariant
  something : most ≠ 0

variable {n : ℕ}

/-- **The limit is `η` times area.** -/
theorem Capacity.eq_area (N : Capacity n) :
    ∃ η : ℝ, 0 < η ∧ ∀ P : Set (EuclideanSpace ℝ (Fin n)), (N.most P).toReal = η * (volume P).toReal := by
  have := N.finite
  have := N.even
  have h := Measure.isAddLeftInvariant_eq_smul N.most (volume : Measure (EuclideanSpace ℝ (Fin n)))
  set r := Measure.addHaarScalarFactor N.most (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hr : r ≠ 0 := fun h0 => N.something (by rw [h, h0, zero_smul])
  refine ⟨r, NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr), fun P => ?_⟩
  rw [h]
  simp [ENNReal.toReal_mul]

/-- **The limit changes at the rate of the expansion.** Neighbouring rays move the patch by `1 + t B` to first order in the
distance `t` along them. The trace of `B` is the expansion. -/
theorem Capacity.after_transport (N : Capacity n) (B : Matrix (Fin n) (Fin n) ℝ)
    (P : Set (EuclideanSpace ℝ (Fin n))) :
    HasDerivAt (fun t : ℝ => (N.most (Matrix.toEuclideanLin (1 + t • B) '' P)).toReal)
      (B.trace * (N.most P).toReal) 0 := by
  have := N.finite
  have := N.even
  have h := Measure.isAddLeftInvariant_eq_smul N.most (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have himage : ∀ t : ℝ, (N.most (Matrix.toEuclideanLin (1 + t • B) '' P)).toReal =
      |(1 + t • B).det| * (N.most P).toReal := fun t => by
    have hdet : LinearMap.det (Matrix.toEuclideanLin (1 + t • B)) = (1 + t • B).det := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [h, smul_apply, smul_apply, Measure.addHaar_image_linearMap, hdet]
    simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    ring
  have hdet : HasDerivAt (fun t : ℝ => (1 + t • B).det) B.trace 0 := by
    have hp : ∀ t : ℝ, (1 + t • B).det = 1 + B.trace * t +
        (det (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C)).divX.divX.eval t * t ^ 2 :=
      fun t => Matrix.det_one_add_smul t B
    simp only [hp]
    set q := (det (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C)).divX.divX
    have h1 : HasDerivAt (fun t : ℝ => 1 + B.trace * t) B.trace 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul B.trace).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => q.eval t * t ^ 2) 0 0 := by
      refine ((q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv ?_
      simp
    exact (h1.add h2).congr_deriv (add_zero _)
  have habs : HasDerivAt (fun t : ℝ => |(1 + t • B).det|) B.trace 0 := by
    refine hdet.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t : ℝ => (1 + t • B).det) 0 := hdet.continuousAt
    have h0 : (0 : ℝ) < (1 + (0 : ℝ) • B).det := by simp
    filter_upwards [hc.eventually (lt_mem_nhds h0)] with t ht
    exact abs_of_pos ht
  simp only [himage]
  exact habs.mul_const _

/-! ## 2. The integral of something that vanishes at the end -/

/-- The mean of `f` over `[-ℓ, 0]`, weighted by the distance from `0`, tends to `f 0`. -/
theorem weighted_mean {f : ℝ → ℝ} (hf : ContinuousAt f 0) (hint : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), IntervalIntegrable f volume (-ℓ) 0) :
    Tendsto (fun ℓ => (∫ s in (-ℓ)..0, -s * f s) / (ℓ ^ 2 / 2)) (𝓝[>] 0) (𝓝 (f 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ℓ < δ := nhdsWithin_le_nhds (gt_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin, hsmall, hint] with ℓ hℓ hℓδ hi
  have hℓ : 0 < ℓ := hℓ
  have hw : 0 < ℓ ^ 2 / 2 := by positivity
  have hcont : IntervalIntegrable (fun s : ℝ => -s * f s) volume (-ℓ) 0 :=
    hi.continuousOn_mul (by fun_prop)
  have hconst : IntervalIntegrable (fun s : ℝ => -s * f 0) volume (-ℓ) 0 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hbase : ∫ s in (-ℓ)..0, -s * f 0 = ℓ ^ 2 / 2 * f 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, integral_id]
    ring
  have hdiff : (∫ s in (-ℓ)..0, -s * f s) - ℓ ^ 2 / 2 * f 0 = ∫ s in (-ℓ)..0, -s * (f s - f 0) := by
    rw [← hbase, ← intervalIntegral.integral_sub hcont hconst]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have hbound : |∫ s in (-ℓ)..0, -s * (f s - f 0)| ≤ ℓ ^ 2 / 2 * (ε / 2) := by
    have h1 : |∫ s in (-ℓ)..0, -s * (f s - f 0)| ≤ ∫ s in (-ℓ)..0, -s * (ε / 2) := by
      have hg : IntervalIntegrable (fun s : ℝ => -s * (ε / 2)) volume (-ℓ) 0 := by
        apply Continuous.intervalIntegrable; fun_prop
      refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (f := fun s : ℝ => -s * (f s - f 0)) (by linarith)
        (ae_of_all _ fun s hs => ?_) hg
      have hs1 : -ℓ < s := hs.1
      have hs2 : s ≤ 0 := hs.2
      have hd : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_nonpos hs2]; linarith
      have hfs := hclose hd
      rw [Real.dist_eq] at hfs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ -s)]
      exact mul_le_mul_of_nonneg_left hfs.le (by linarith)
    have h2 : ∫ s in (-ℓ)..0, -s * (ε / 2) = ℓ ^ 2 / 2 * (ε / 2) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, integral_id]
      ring
    rwa [h2] at h1
  rw [Real.dist_eq]
  have e : (∫ s in (-ℓ)..0, -s * f s) / (ℓ ^ 2 / 2) - f 0 =
      (∫ s in (-ℓ)..0, -s * (f s - f 0)) / (ℓ ^ 2 / 2) := by
    rw [← hdiff]; field_simp
  rw [e, abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  nlinarith

/-! ## 3. Heat and area of a small patch -/

variable {d : ℕ} {m : Metric d} {p u : Vec d}

/-- The energy along the rays, `T_ab k^a k^b`. -/
def flux (T : Tensor d) (k : Velocity d) : Scalar d := ∑ a, ∑ b, T a b * k a * k b

/-- A path that reaches `p` with the velocity `u` of the rays there. -/
structure Reaches (γ : ℝ → Vec d) (p u : Vec d) : Prop where
  smooth : ContDiff ℝ 1 γ
  arrives : γ 0 = p
  along : HasDerivAt γ u 0

/-- **The heat through a small patch.** The boost that vanishes at `p` is `κ` times the distance before `p`. The boost energy
through the piece of horizon within `ℓ` of `p` is `κ T_ab u^a u^b ℓ²/2` to leading order, for each unit of area across it. -/
theorem heat_of_patch (T : Tensor d) (k : Velocity d) (hk : value p k = u) (κ : ℝ) {γ : ℝ → Vec d} (hγ : Reaches γ p u) :
    Tendsto (fun ℓ => (∫ s in (-ℓ)..0, κ * -s * ev (γ s) (flux T k)) / (ℓ ^ 2 / 2)) (𝓝[>] 0)
      (𝓝 (κ * (u ⬝ᵥ (atPoint p T *ᵥ u)))) := by
  have hc : Continuous fun s => ev (γ s) (flux T k) :=
    (show ContDiff ℝ ∞ (flux T k).val from (flux T k).property).continuous.comp hγ.smooth.continuous
  have h := (weighted_mean hc.continuousAt (Eventually.of_forall fun ℓ => hc.intervalIntegrable _ _)).const_mul κ
  have hv : ev (γ 0) (flux T k) = u ⬝ᵥ (atPoint p T *ᵥ u) := by
    rw [hγ.arrives, ← hk]
    simp only [flux, map_sum, map_mul, dotProduct, Matrix.mulVec, atPoint, value, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hv] at h
  refine h.congr fun ℓ => ?_
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_congr fun s _ => by ring

/-- **The area change of a small patch.** The rays do not expand at `p`. The area of the piece of horizon within `ℓ` of `p`
changes by `R_ab u^a u^b ℓ²/2` to leading order, for each unit of area across it. -/
theorem area_of_patch (q : JetEquilibrium m p u) {γ : ℝ → Vec d} (hγ : Reaches γ p u) :
    Tendsto (fun ℓ => (∫ s in (-ℓ)..0, ev (γ s) (expansion m q.k)) / (ℓ ^ 2 / 2)) (𝓝[>] 0)
      (𝓝 (u ⬝ᵥ (atPoint p (ricci m) *ᵥ u))) := by
  set θ : Scalar d := expansion m q.k
  have hθ : ContDiff ℝ ∞ θ.val := θ.property
  have hc : ContDiff ℝ 1 fun s => θ.val (γ s) := (hθ.of_le (by simp)).comp hγ.smooth
  -- the expansion divided by the distance, which is continuous up to `p`
  have hder : HasDerivAt (fun s => θ.val (γ s)) (-(u ⬝ᵥ (atPoint p (ricci m) *ᵥ u))) 0 := by
    have h1 : HasFDerivAt θ.val (fderiv ℝ θ.val (γ 0)) (γ 0) := (hθ.differentiable (by simp) _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) hγ.along
    have h3 : fderiv ℝ θ.val (γ 0) u = -(u ⬝ᵥ (atPoint p (ricci m) *ᵥ u)) := by
      rw [← raychaudhuri_focusing_jet q, hγ.arrives]
      have hu : u = ∑ i, u i • (Pi.single i 1 : Vec d) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, along, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ev p (q.k i) = u i from congrFun q.tangent i]
      rfl
    rw [h3] at h2
    exact h2
  have hzero : θ.val (γ 0) = 0 := by rw [hγ.arrives]; exact expansion_zero_jet q
  have hslope : ContinuousAt (dslope (fun s => θ.val (γ s)) 0) 0 := continuousAt_dslope_same.mpr hder.differentiableAt
  have hcd : Continuous (dslope (fun s => θ.val (γ s)) 0) := by
    rw [continuous_iff_continuousAt]
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · exact hslope
    · exact (continuousAt_dslope_of_ne hs).mpr hc.continuous.continuousAt
  have h := (weighted_mean hcd.continuousAt (Eventually.of_forall fun ℓ => hcd.intervalIntegrable _ _)).neg
  rw [dslope_same, hder.deriv, neg_neg] at h
  refine h.congr fun ℓ => ?_
  rw [← neg_div, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hs := sub_smul_dslope (fun s => θ.val (γ s)) 0 s
  simp only [sub_zero, smul_eq_mul, hzero] at hs
  change -(-s * dslope (fun s => θ.val (γ s)) 0 s) = θ.val (γ s)
  linarith

end

end DimensionalUnification.Geometry

#print axioms DimensionalUnification.Geometry.Capacity.eq_area
#print axioms DimensionalUnification.Geometry.Capacity.after_transport
#print axioms DimensionalUnification.Geometry.heat_of_patch
#print axioms DimensionalUnification.Geometry.area_of_patch
