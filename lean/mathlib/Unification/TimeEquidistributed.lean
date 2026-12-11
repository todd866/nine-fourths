import Unification.TimeLineMoments
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Equidistribution on finite prime tori

For each cutoff `P`, the time average of every continuous observable of the prime phases
converges to its integral under the product Haar law. The `π(P)` circle coordinates are
independent under this limiting law.

**THEOREM** (`timeAvg_char_tendsto`). For every integer frequency vector `k` of the clocks
`p ≤ P`, the time average over `[0, T]` of `exp (i ∑_p k_p t log p)` tends to `1` if `k = 0` and to
`0` otherwise. The frequency `∑_p k_p log p` vanishes only at `k = 0` because the prime logarithms
are independent over `ℚ` (`NestedTorus.primeLog_independent`, through
`TimeLineHull.primeCombination_ne_zero`); the average is then `TimeLineHull.tendsto_timeAvg_exp`.

**THEOREM** (`integral_freqChar`). The same character averages over the torus to `1` if `k = 0`
and to `0` otherwise: the translation argument of `TimeLineMoments.integral_torusChar`, for an
arbitrary integer vector instead of the exponent vector of a word.

**THEOREM** (`timeAvg_tendsto_integral`, `timeAvg_tendsto_integral_real`). For every continuous
`f` on the torus, complex or real, the time average of `f ∘ timePhase` over `[0, T]` tends to the
integral of `f` over the torus. Characters satisfy it by the two theorems above, so trigonometric
polynomials do by linearity. They form a star subalgebra (`trigPoly`) that separates points, hence
are dense in `C(PhaseTorus s, ℂ)`, and an `ε/3` argument passes the limit to every continuous `f`.

**THEOREM** (`timeAvg_set_limsup_le`, `timeAvg_set_liminf_ge`). On the torus indexed by
`primeClocks P`, for each closed `F`,
`limsup_T (1/T) |{t ∈ [0, T] : timePhase t ∈ F}| ≤ torusMeasure F`, and for every open `G`,
`torusMeasure G ≤ liminf_T (1/T) |{t ∈ [0, T] : timePhase t ∈ G}|`. The normalised push-forward
of Lebesgue measure on `[0, T]` (`timeMeasure`) is a probability measure for `T > 0`. These measures
converge weakly to product Haar measure, which gives both set bounds.

**THEOREM** (`prime_tori_equidistributed_unbounded_card`). For every `P`, the time averages of
continuous complex observables converge to their product Haar integrals. There are `π(P)`
circle coordinates, and `π(P) → ∞` as the cutoff grows.

Density in the infinite product
is a consequence one can draw using its finite-coordinate neighbourhoods. A claim about the
dimension of physical time would be a separate interpretation.
-/

namespace Unification.TimeEquidistributed

open Unification.TimeLineHull Unification.TimeLineMoments
open scoped BigOperators Topology
open MeasureTheory Filter Set

noncomputable section

/-! ## Characters of integer frequency vectors -/

/-- **DEFINITION**. The character of an integer frequency vector `k` on the torus of phases: each
circle raised to the frequency of its clock. -/
def freqChar (s : Finset ℕ) (k : ↥s → ℤ) (θ : PhaseTorus s) : ℂ :=
  ∏ q : ↥s, ((AddCircle.toCircle (θ q) : Circle) : ℂ) ^ k q

/-- The character of a word is the character of its exponent vector. -/
lemma torusChar_eq_freqChar (s : Finset ℕ) {m : ℕ} (w : Word s m) :
    torusChar s w = freqChar s (fun q => exponent s w (q : ℕ)) := rfl

lemma continuous_freqChar (s : Finset ℕ) (k : ↥s → ℤ) : Continuous (freqChar s k) := by
  classical
  unfold freqChar
  apply continuous_finsetProd
  intro q _
  have h1 : Continuous (fun θ : PhaseTorus s => ((AddCircle.toCircle (θ q) : Circle) : ℂ)) :=
    continuous_subtype_val.comp
      ((AddCircle.continuous_toCircle (T := 2 * Real.pi)).comp (continuous_apply q))
  exact h1.zpow₀ (k q) (fun _ => Or.inl (Circle.coe_ne_zero _))

lemma norm_freqChar (s : Finset ℕ) (k : ↥s → ℤ) (θ : PhaseTorus s) : ‖freqChar s k θ‖ = 1 := by
  unfold freqChar
  rw [norm_prod]
  refine Finset.prod_eq_one fun q _ => ?_
  rw [norm_zpow, Circle.norm_coe, one_zpow]

lemma freqChar_add (s : Finset ℕ) (k l : ↥s → ℤ) (θ : PhaseTorus s) :
    freqChar s (k + l) θ = freqChar s k θ * freqChar s l θ := by
  unfold freqChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Pi.add_apply, zpow_add₀ (Circle.coe_ne_zero _)]

lemma freqChar_zero (s : Finset ℕ) (θ : PhaseTorus s) : freqChar s 0 θ = 1 := by
  simp [freqChar]

lemma star_freqChar (s : Finset ℕ) (k : ↥s → ℤ) (θ : PhaseTorus s) :
    star (freqChar s k θ) = freqChar s (-k) θ := by
  unfold freqChar
  rw [star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have hinv : star ((AddCircle.toCircle (θ q) : Circle) : ℂ) =
      ((AddCircle.toCircle (θ q) : Circle) : ℂ)⁻¹ :=
    (Complex.inv_eq_conj (Circle.norm_coe _)).symm
  rw [star_zpow₀, hinv, Pi.neg_apply, zpow_neg, inv_zpow]

/-- Along the time line the character of `k` is `exp (i (∑ k_p log p) t)`. -/
lemma freqChar_timePhase (s : Finset ℕ) (k : ↥s → ℤ) (t : ℝ) :
    freqChar s k (timePhase s t) =
      Complex.exp (Complex.I * (((∑ q : ↥s, (k q : ℝ) * Real.log (q : ℕ)) : ℝ) * t)) := by
  unfold freqChar timePhase
  have h2 : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  simp_rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, h2, one_mul, ← Complex.exp_int_mul,
    ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The frequency `∑ k_p log p` of an integer vector of prime clocks vanishes only at `k = 0`. -/
lemma freqLog_eq_zero_iff (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ↥s → ℤ) :
    (∑ q : ↥s, (k q : ℝ) * Real.log (q : ℕ)) = 0 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    obtain ⟨q, hq⟩ : ∃ q, k q ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hk (funext hall)
    exact primeCombination_ne_zero (fun q : ↥s => (q : ℕ)) Subtype.val_injective Finset.univ
      (fun q _ => hs q q.property) k ⟨q, Finset.mem_univ _, hq⟩ h
  · rintro rfl
    simp

/-- **THEOREM**. For every integer frequency vector `k` of the prime clocks `p ≤ P`, the time
average over `[0, T]` of `exp (i ∑_p k_p t log p)` tends to `1` if `k = 0` and to `0` otherwise. -/
theorem timeAvg_char_tendsto (P : ℕ) (k : ↥(primeClocks P) → ℤ) :
    Tendsto (fun T => timeAvg (fun t => Complex.exp
        (Complex.I * ∑ q : ↥(primeClocks P), (k q : ℝ) * t * Real.log (q : ℕ))) T) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
  have hfun : (fun t : ℝ => Complex.exp
      (Complex.I * ∑ q : ↥(primeClocks P), (k q : ℝ) * t * Real.log (q : ℕ))) =
      fun t : ℝ => Complex.exp (Complex.I *
        (((∑ q : ↥(primeClocks P), (k q : ℝ) * Real.log (q : ℕ)) : ℝ) * t)) := by
    funext t
    congr 2
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hfun]
  have h := tendsto_timeAvg_exp (∑ q : ↥(primeClocks P), (k q : ℝ) * Real.log (q : ℕ))
  simp only [freqLog_eq_zero_iff _ (primeClocks_prime P) k] at h
  exact h

/-- The same limit for the character read along the time line, for any finite set of primes. -/
lemma timeAvg_freqChar_tendsto (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ↥s → ℤ) :
    Tendsto (fun T => timeAvg (fun t => freqChar s k (timePhase s t)) T) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
  simp_rw [freqChar_timePhase]
  have h := tendsto_timeAvg_exp (∑ q : ↥s, (k q : ℝ) * Real.log (q : ℕ))
  simp only [freqLog_eq_zero_iff s hs k] at h
  exact h

/-- **THEOREM**. A character of the torus averages to `1` when its frequency vector vanishes and to
`0` otherwise. -/
theorem integral_freqChar (s : Finset ℕ) (k : ↥s → ℤ) :
    (∫ θ, freqChar s k θ ∂torusMeasure s) = if k = 0 then 1 else 0 := by
  classical
  by_cases hzero : k = 0
  · subst hzero
    simp [freqChar_zero]
  · obtain ⟨q₀, hq₀⟩ : ∃ q, k q ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hzero (funext hall)
    have hcont := continuous_freqChar s k
    set a : PhaseTorus s := fun q => if q = q₀ then
        (((Real.pi / (k q₀ : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) else 0 with ha
    have hshift : (∫ θ, freqChar s k (a + θ) ∂torusMeasure s) =
        ∫ θ, freqChar s k θ ∂torusMeasure s := by
      have hmp := measurePreserving_add_left (torusMeasure s) a
      calc (∫ θ, freqChar s k (a + θ) ∂torusMeasure s) =
          ∫ y, freqChar s k y ∂Measure.map (fun x => a + x) (torusMeasure s) :=
            (MeasureTheory.integral_map hmp.measurable.aemeasurable
              hcont.aestronglyMeasurable).symm
        _ = ∫ θ, freqChar s k θ ∂torusMeasure s := by rw [hmp.map_eq]
    have hmul (θ : PhaseTorus s) : freqChar s k (a + θ) = freqChar s k a * freqChar s k θ := by
      unfold freqChar
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul, mul_zpow]
    have hA : freqChar s k a ≠ 1 := by
      have hval : freqChar s k a =
          ((AddCircle.toCircle (((Real.pi / (k q₀ : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) :
            Circle) : ℂ) ^ (k q₀) := by
        unfold freqChar
        rw [Finset.prod_eq_single_of_mem q₀ (Finset.mem_univ _)]
        · simp only [ha]
          simp
        · intro b _ hb
          simp only [ha]
          simp [hb]
      rw [hval]
      exact toCircle_pow_ne_one hq₀
    have hI : (∫ θ, freqChar s k θ ∂torusMeasure s) =
        freqChar s k a * ∫ θ, freqChar s k θ ∂torusMeasure s := by
      calc (∫ θ, freqChar s k θ ∂torusMeasure s) =
          ∫ θ, freqChar s k (a + θ) ∂torusMeasure s := hshift.symm
        _ = ∫ θ, freqChar s k a * freqChar s k θ ∂torusMeasure s :=
          MeasureTheory.integral_congr_ae (Eventually.of_forall hmul)
        _ = freqChar s k a * ∫ θ, freqChar s k θ ∂torusMeasure s :=
          MeasureTheory.integral_const_mul _ _
    have hstep : (freqChar s k a - 1) * (∫ θ, freqChar s k θ ∂torusMeasure s) = 0 := by
      calc (freqChar s k a - 1) * (∫ θ, freqChar s k θ ∂torusMeasure s)
          = freqChar s k a * (∫ θ, freqChar s k θ ∂torusMeasure s) -
              ∫ θ, freqChar s k θ ∂torusMeasure s := by ring
        _ = 0 := by rw [← hI]; ring
    rcases mul_eq_zero.mp hstep with h | h
    · exact absurd (sub_eq_zero.mp h) hA
    · simp [h, hzero]

/-! ## Trigonometric polynomials are dense -/

/-- **DEFINITION**. The character of `k` as a continuous function on the torus. -/
def freqCharCM (s : Finset ℕ) (k : ↥s → ℤ) : C(PhaseTorus s, ℂ) :=
  ⟨freqChar s k, continuous_freqChar s k⟩

/-- A unit frequency on one clock reads that clock's circle. -/
lemma freqChar_single (s : Finset ℕ) (i : ↥s) (θ : PhaseTorus s) :
    freqChar s (Pi.single i 1) θ = ((AddCircle.toCircle (θ i) : Circle) : ℂ) := by
  classical
  unfold freqChar
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro b _ hb
    simp [hb]

/-- **DEFINITION**. The trigonometric polynomials on the torus: the star subalgebra of
`C(PhaseTorus s, ℂ)` generated by the characters. -/
def trigPoly (s : Finset ℕ) : StarSubalgebra ℂ C(PhaseTorus s, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (freqCharCM s))
  star_mem' := by
    change Algebra.adjoin ℂ (range (freqCharCM s)) ≤
      star (Algebra.adjoin ℂ (range (freqCharCM s)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    refine Algebra.subset_adjoin ⟨-k, ?_⟩
    ext1 θ
    show freqChar s (-k) θ = star (freqChar s k θ)
    exact (star_freqChar s k θ).symm

/-- The trigonometric polynomials are the linear span of the characters. -/
lemma trigPoly_coe (s : Finset ℕ) :
    (trigPoly s).toSubalgebra.toSubmodule = Submodule.span ℂ (range (freqCharCM s)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_)
    Submodule.subset_span
  · ext θ
    exact freqChar_zero s θ
  · rintro _ _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    refine ⟨k + l, ?_⟩
    ext θ
    exact freqChar_add s k l θ

/-- The trigonometric polynomials separate the points of the torus. -/
lemma trigPoly_separatesPoints (s : Finset ℕ) : (trigPoly s).SeparatesPoints := by
  classical
  intro x y hxy
  rw [Ne, funext_iff, not_forall] at hxy
  obtain ⟨i, hi⟩ := hxy
  refine ⟨_, ⟨freqCharCM s (Pi.single i 1), Algebra.subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  show freqChar s (Pi.single i 1) x ≠ freqChar s (Pi.single i 1) y
  rw [freqChar_single, freqChar_single]
  intro h
  exact hi (AddCircle.injective_toCircle (by positivity) (Circle.coe_inj.mp h))

/-- The linear span of the characters is dense in `C(PhaseTorus s, ℂ)` (Stone–Weierstrass). -/
lemma span_freqChar_closure_eq_top (s : Finset ℕ) :
    (Submodule.span ℂ (range (freqCharCM s))).topologicalClosure = ⊤ := by
  rw [← trigPoly_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (trigPoly_separatesPoints s))

/-! ## The ε/3 argument -/

lemma continuous_timePhase (s : Finset ℕ) : Continuous (timePhase s) :=
  continuous_pi fun _ => (AddCircle.continuous_mk' (2 * Real.pi)).comp
    (continuous_id.mul continuous_const)

lemma integrable_cm (s : Finset ℕ) (f : C(PhaseTorus s, ℂ)) :
    Integrable (fun θ => f θ) (torusMeasure s) :=
  ⟨f.continuous.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := ‖f‖) (ae_of_all _ fun θ => f.norm_coe_le_norm θ)⟩

lemma intervalIntegrable_cm (s : Finset ℕ) (f : C(PhaseTorus s, ℂ)) (T : ℝ) :
    IntervalIntegrable (fun t => f (timePhase s t)) volume 0 T :=
  (f.continuous.comp (continuous_timePhase s)).intervalIntegrable 0 T

lemma norm_timeAvg_le {g : ℝ → ℂ} {ε T : ℝ} (hT : 0 < T) (hg : ∀ t, ‖g t‖ ≤ ε) :
    ‖timeAvg g T‖ ≤ ε := by
  rw [timeAvg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (fun t _ => hg t)
  rw [sub_zero, abs_of_pos hT] at h
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, g t‖ ≤ T⁻¹ * (ε * T) := by gcongr
    _ = ε := by field_simp

/-- A limit is reached when, for every `ε`, it is approached within `ε` by a convergent family. -/
lemma tendsto_of_approx {F : ℝ → ℂ} {I : ℂ}
    (h : ∀ ε > 0, ∃ G : ℝ → ℂ, ∃ J : ℂ, Tendsto G atTop (𝓝 J) ∧
      (∀ᶠ T in atTop, ‖F T - G T‖ ≤ ε) ∧ ‖I - J‖ ≤ ε) :
    Tendsto F atTop (𝓝 I) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨G, J, hG, hFG, hIJ⟩ := h (ε / 4) (by positivity)
  filter_upwards [hFG, Metric.tendsto_nhds.mp hG (ε / 4) (by positivity)] with T h1 h2
  rw [dist_eq_norm] at h2 ⊢
  have e : F T - I = (F T - G T) + (G T - J) - (I - J) := by ring
  calc ‖F T - I‖ = ‖(F T - G T) + (G T - J) - (I - J)‖ := by rw [e]
    _ ≤ ‖F T - G T‖ + ‖G T - J‖ + ‖I - J‖ := by
      refine (norm_sub_le _ _).trans ?_
      gcongr
      exact norm_add_le _ _
    _ < ε := by linarith

/-- Weyl's property holds for every trigonometric polynomial. -/
lemma weyl_span (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {f : C(PhaseTorus s, ℂ)}
    (hf : f ∈ Submodule.span ℂ (range (freqCharCM s))) :
    Tendsto (fun T => timeAvg (fun t => f (timePhase s t)) T) atTop
      (𝓝 (∫ θ, f θ ∂torusMeasure s)) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, rfl⟩ := hg
    have h := timeAvg_freqChar_tendsto s hs k
    rw [← integral_freqChar s k] at h
    exact h
  | zero =>
    simp [timeAvg]
  | add f g _ _ ihf ihg =>
    have e : (fun T => timeAvg (fun t => (f + g) (timePhase s t)) T) =
        fun T => timeAvg (fun t => f (timePhase s t)) T +
          timeAvg (fun t => g (timePhase s t)) T :=
      funext fun T => timeAvg_add (fun t => f (timePhase s t)) (fun t => g (timePhase s t)) T
        (intervalIntegrable_cm s f T) (intervalIntegrable_cm s g T)
    rw [e]
    have hi : (∫ θ, (f + g) θ ∂torusMeasure s) =
        (∫ θ, f θ ∂torusMeasure s) + ∫ θ, g θ ∂torusMeasure s := by
      simp only [ContinuousMap.add_apply]
      exact integral_add (integrable_cm s f) (integrable_cm s g)
    rw [hi]
    exact ihf.add ihg
  | smul c f _ ih =>
    have e : (fun T => timeAvg (fun t => (c • f) (timePhase s t)) T) =
        fun T => c * timeAvg (fun t => f (timePhase s t)) T :=
      funext fun T => TimeLineFourth.timeAvg_const_mul c (fun t => f (timePhase s t)) T
    rw [e]
    have hi : (∫ θ, (c • f) θ ∂torusMeasure s) = c * ∫ θ, f θ ∂torusMeasure s := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact integral_const_mul c _
    rw [hi]
    exact (tendsto_const_nhds (x := c)).mul ih

/-- Weyl's equidistribution for every continuous observable of a finite set of prime clocks. -/
lemma weyl_cm (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (f : C(PhaseTorus s, ℂ)) :
    Tendsto (fun T => timeAvg (fun t => f (timePhase s t)) T) atTop
      (𝓝 (∫ θ, f θ ∂torusMeasure s)) := by
  have hdense : f ∈ closure (Submodule.span ℂ (range (freqCharCM s)) : Set C(PhaseTorus s, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_freqChar_closure_eq_top]
    trivial
  refine tendsto_of_approx fun ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hdense ε hε
  have hpt : ∀ θ, ‖f θ - g θ‖ ≤ ε := fun θ => by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist θ).trans hfg.le
  refine ⟨_, _, weyl_span s hs hg, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have e : timeAvg (fun t => f (timePhase s t)) T - timeAvg (fun t => g (timePhase s t)) T =
        timeAvg (fun t => f (timePhase s t) - g (timePhase s t)) T := by
      simp only [timeAvg]
      rw [intervalIntegral.integral_sub (intervalIntegrable_cm s f T)
        (intervalIntegrable_cm s g T), smul_sub]
    rw [e]
    exact norm_timeAvg_le hT fun t => hpt _
  · rw [← integral_sub (integrable_cm s f) (integrable_cm s g)]
    have h := norm_integral_le_of_norm_le_const (μ := torusMeasure s)
      (f := fun θ => f θ - g θ) (ae_of_all _ hpt)
    rwa [probReal_univ, mul_one] at h

/-- **THEOREM** (Weyl equidistribution). For every continuous `f` on the torus of the prime clocks
`p ≤ P`, the time average of `f (t log p mod 2π)_p` over `[0, T]` tends to the integral of `f`
over the torus as `T → ∞`. -/
theorem timeAvg_tendsto_integral (P : ℕ) (f : PhaseTorus (primeClocks P) → ℂ)
    (hf : Continuous f) :
    Tendsto (fun T => timeAvg (fun t => f (timePhase (primeClocks P) t)) T) atTop
      (𝓝 (∫ θ, f θ ∂torusMeasure (primeClocks P))) :=
  weyl_cm (primeClocks P) (primeClocks_prime P) ⟨f, hf⟩

/-- Weyl's equidistribution for real observables of a finite set of prime clocks. -/
lemma weyl_real (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (f : PhaseTorus s → ℝ)
    (hf : Continuous f) :
    Tendsto (fun T => timeAvg (fun t => f (timePhase s t)) T) atTop
      (𝓝 (∫ θ, f θ ∂torusMeasure s)) := by
  have h := weyl_cm s hs ⟨fun θ => (f θ : ℂ), Complex.continuous_ofReal.comp hf⟩
  have hre := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, ContinuousMap.coe_mk] at hre
  have hi : (∫ θ, ((f θ : ℝ) : ℂ) ∂torusMeasure s) = ((∫ θ, f θ ∂torusMeasure s : ℝ) : ℂ) :=
    integral_ofReal
  simp only [TimeLineFourth.timeAvg_ofReal, hi, Complex.ofReal_re] at hre
  exact hre

/-- **THEOREM** (Weyl equidistribution, real form). For every continuous real `f` on the torus of
the prime clocks `p ≤ P`, the time average of `f` along the time line tends to its torus integral. -/
theorem timeAvg_tendsto_integral_real (P : ℕ) (f : PhaseTorus (primeClocks P) → ℝ)
    (hf : Continuous f) :
    Tendsto (fun T => timeAvg (fun t => f (timePhase (primeClocks P) t)) T) atTop
      (𝓝 (∫ θ, f θ ∂torusMeasure (primeClocks P))) :=
  weyl_real (primeClocks P) (primeClocks_prime P) f hf

/-! ## Time spent in a set -/

/-- **DEFINITION**. The time measure on the torus: Lebesgue measure on `[0, T]`, carried onto the
torus by the time line and divided by `T`. It is a probability measure for `T > 0`. -/
def timeMeasure (s : Finset ℕ) (T : ℝ) : Measure (PhaseTorus s) :=
  ENNReal.ofReal T⁻¹ • (volume.restrict (Icc (0 : ℝ) T)).map (timePhase s)

lemma timeMeasure_apply (s : Finset ℕ) (T : ℝ) {A : Set (PhaseTorus s)} (hA : MeasurableSet A) :
    timeMeasure s T A = ENNReal.ofReal T⁻¹ * volume {t : ℝ | t ∈ Icc 0 T ∧ timePhase s t ∈ A} := by
  rw [timeMeasure, smul_apply, Measure.map_apply (continuous_timePhase s).measurable hA,
    Measure.restrict_apply (hA.preimage (continuous_timePhase s).measurable), smul_eq_mul]
  congr 2
  ext t
  simp [and_comm]

lemma timeMeasure_isProbability (s : Finset ℕ) {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (timeMeasure s T) := by
  constructor
  rw [timeMeasure_apply s T MeasurableSet.univ]
  simp only [mem_univ, and_true, ofPred_mem_eq, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), inv_mul_cancel₀ hT.ne', ENNReal.ofReal_one]

lemma integral_timeMeasure (s : Finset ℕ) {T : ℝ} (hT : 0 < T) (f : PhaseTorus s → ℝ)
    (hf : Continuous f) :
    ∫ θ, f θ ∂timeMeasure s T = timeAvg (fun t => f (timePhase s t)) T := by
  rw [timeMeasure, integral_smul_measure,
    integral_map (continuous_timePhase s).aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT.le, timeAvg]

/-- **DEFINITION**. The time measure as a probability measure, read at `max T 1`. -/
def timeProb (s : Finset ℕ) (T : ℝ) : ProbabilityMeasure (PhaseTorus s) :=
  ⟨timeMeasure s (max T 1), timeMeasure_isProbability s (lt_max_of_lt_right one_pos)⟩

/-- **DEFINITION**. The torus measure as a probability measure. -/
def torusProb (s : Finset ℕ) : ProbabilityMeasure (PhaseTorus s) := ⟨torusMeasure s, inferInstance⟩

lemma timeProb_eq (s : Finset ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (timeProb s T : Measure (PhaseTorus s)) = timeMeasure s T := by
  show timeMeasure s (max T 1) = timeMeasure s T
  rw [max_eq_left hT]

/-- For a finite set of prime indices, the time probability measures converge weakly
to product Haar measure. -/
lemma tendsto_timeProb (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Tendsto (timeProb s) atTop (𝓝 (torusProb s)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have h := weyl_real s hs (fun θ => f θ) f.continuous
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [timeProb_eq s hT, integral_timeMeasure s (by linarith) _ f.continuous]

/-- **THEOREM** (portmanteau, closed sets). For every closed set `F` of the torus of the prime
clocks `p ≤ P`, `limsup_{T → ∞} (1/T) |{t ∈ [0, T] : (t log p mod 2π)_p ∈ F}| ≤ torusMeasure F`. -/
theorem timeAvg_set_limsup_le (P : ℕ) {F : Set (PhaseTorus (primeClocks P))} (hF : IsClosed F) :
    limsup (fun T => ENNReal.ofReal T⁻¹ *
        volume {t : ℝ | t ∈ Icc 0 T ∧ timePhase (primeClocks P) t ∈ F}) atTop ≤
      torusMeasure (primeClocks P) F := by
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (tendsto_timeProb _ (primeClocks_prime P)) hF
  have e : (fun T => (timeProb (primeClocks P) T : Measure _) F) =ᶠ[atTop]
      fun T => ENNReal.ofReal T⁻¹ *
        volume {t : ℝ | t ∈ Icc 0 T ∧ timePhase (primeClocks P) t ∈ F} := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [timeProb_eq _ hT, timeMeasure_apply _ T hF.measurableSet]
  rw [limsup_congr e] at h
  exact h

/-- **THEOREM** (portmanteau, open sets). For every open set `G` of the torus of the prime clocks
`p ≤ P`, `torusMeasure G ≤ liminf_{T → ∞} (1/T) |{t ∈ [0, T] : (t log p mod 2π)_p ∈ G}|`. -/
theorem timeAvg_set_liminf_ge (P : ℕ) {G : Set (PhaseTorus (primeClocks P))} (hG : IsOpen G) :
    torusMeasure (primeClocks P) G ≤
      liminf (fun T => ENNReal.ofReal T⁻¹ *
        volume {t : ℝ | t ∈ Icc 0 T ∧ timePhase (primeClocks P) t ∈ G}) atTop := by
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (tendsto_timeProb _ (primeClocks_prime P)) hG
  have e : (fun T => (timeProb (primeClocks P) T : Measure _) G) =ᶠ[atTop]
      fun T => ENNReal.ofReal T⁻¹ *
        volume {t : ℝ | t ∈ Icc 0 T ∧ timePhase (primeClocks P) t ∈ G} := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [timeProb_eq _ hT, timeMeasure_apply _ T hG.measurableSet]
  rw [liminf_congr e] at h
  exact h

/-! ## Equidistribution with an unbounded number of prime coordinates -/

/-- **THEOREM**. For every `P` and every continuous observable of the first `π(P)` prime clocks, its
time average converges to the product Haar integral. There are `π(P)` coordinates at cutoff
`P`, and their number tends to infinity as `P → ∞`. -/
theorem prime_tori_equidistributed_unbounded_card :
    (∀ P : ℕ, ∀ f : PhaseTorus (primeClocks P) → ℂ, Continuous f →
      Tendsto (fun T => timeAvg (fun t => f (timePhase (primeClocks P) t)) T) atTop
        (𝓝 (∫ θ, f θ ∂torusMeasure (primeClocks P)))) ∧
    (∀ P : ℕ, Fintype.card ↥(primeClocks P) = Nat.primeCounting P) ∧
    Tendsto Nat.primeCounting atTop atTop :=
  ⟨timeAvg_tendsto_integral, fun P => by rw [Fintype.card_coe, primeClocks_card],
    Nat.tendsto_primeCounting⟩

@[deprecated (since := "2026-12-11")]
alias time_line_is_infinite_dimensional := prime_tori_equidistributed_unbounded_card

#print axioms timeAvg_char_tendsto
#print axioms integral_freqChar
#print axioms timeAvg_tendsto_integral
#print axioms timeAvg_tendsto_integral_real
#print axioms timeAvg_set_limsup_le
#print axioms timeAvg_set_liminf_ge
#print axioms prime_tori_equidistributed_unbounded_card

end

end Unification.TimeEquidistributed

/-!
## Scope of the equidistribution results

`weyl_cm`, `weyl_real` and `tendsto_timeProb` apply to any finite set of prime indices.
`timeProb` uses `max T 1` as its endpoint and agrees with `timeMeasure` for `T ≥ 1`.
For the cutoff set `primeClocks P`, weak convergence gives the closed-set limsup bound
`timeAvg_set_limsup_le` and the open-set liminf bound `timeAvg_set_liminf_ge`.
The coordinate count grows as the cutoff `P` varies.
-/
