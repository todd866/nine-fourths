import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Unification.GlobalMarkov.StripBounds

/-!
# Proposition 1: the relaxation gap is bounded by real-time locality

Kim's Proposition 1: for `H = H_L + H_R`,
`F⋆ − F⋆_{A:C|B} ≤ ∫ π / sinh²(πt) · log ‖e^{-iβtH}‖_{A:C|B} dt`.

The one step taken as a hypothesis is the strip Poisson–Jensen (Hirschman) inequality
`StripPoissonJensen`: for `F` bounded and analytic on `0 ≤ Re z ≤ 1/2` with
`|F(it)| ≤ e^{u(t)}` and `|F(1/2 + it)| ≤ 1`,
`|F(x)| ≤ exp ∫ P(x,t) u(t) dt`, `P(x,t) = sin 2πx / (cosh 2πt − cos 2πx)` (eq. 15).
This is classical complex analysis (Hirschman 1952; Reed–Simon II, appendix to IX.4)
not yet in Mathlib, which has the three-line theorem and the Poisson formula on discs.

Everything else is proved: the kernel bound `P(x,t) ≤ x · π / sinh²(πt)`, the passage
`x → 0⁺` (`deriv_le_of_norm_le_exp`), the boundary data of the strip function, and the
conclusion `prop1_pair` for every full-rank consistent pair, stated with the lower
Lebesgue integral (always defined; the integrand is nonnegative). `prop1` takes the
infimum `medStar` over full-rank consistent pairs (nonempty: `maximallyMixed`) and assumes
the integral is finite. The paper's infimum also admits singular pairs.
-/

namespace Unification.GlobalMarkov

open Matrix Complex MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

/-- Poisson kernel of the edge `Re z = 0` of the strip `0 < Re z < 1/2`, at the point `x`. -/
def poissonStrip (x t : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) / (Real.cosh (2 * Real.pi * t) - Real.cos (2 * Real.pi * x))

/-- The limiting kernel `π / sinh²(πt)` of Proposition 1. -/
def sinhKernel (t : ℝ) : ℝ := Real.pi / Real.sinh (Real.pi * t) ^ 2

/-- **Hypothesis (strip Poisson–Jensen / Hirschman).** For an entire `F` bounded on the
closed strip `0 ≤ Re z ≤ 1/2`, a bounded continuous `u` with `|F(it)| ≤ e^{u(t)}` and
`|F(1/2 + it)| ≤ 1`, every `0 < x < 1/2` has `|F(x)| ≤ exp ∫ P(x,t) u(t) dt`.
Classical (subharmonicity of `log |F|` and the Poisson integral on the strip); not in
Mathlib v4.36. -/
structure StripPoissonJensen : Prop where
  bound : ∀ (F : ℂ → ℂ) (u : ℝ → ℝ), Differentiable ℂ F →
    (∃ M, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → ‖F z‖ ≤ M) →
    Continuous u → (∃ K, ∀ t, |u t| ≤ K) →
    (∀ t : ℝ, ‖F (I * t)‖ ≤ Real.exp (u t)) → (∀ t : ℝ, ‖F (1/2 + I * t)‖ ≤ 1) →
    ∀ x : ℝ, 0 < x → x < 1/2 → ‖F x‖ ≤ Real.exp (∫ t, poissonStrip x t * u t)

/-! ### The kernel -/

theorem cos_lt_one_of_mem {x : ℝ} (h0 : 0 < x) (h1 : x < 1/2) :
    Real.cos (2 * Real.pi * x) < 1 := by
  have hpi := Real.pi_pos
  have : Real.cos (2 * Real.pi * x) < Real.cos 0 := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)
  simpa using this

theorem poissonStrip_denom_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1/2) (t : ℝ) :
    0 < Real.cosh (2 * Real.pi * t) - Real.cos (2 * Real.pi * x) := by
  have := cos_lt_one_of_mem h0 h1
  have := Real.one_le_cosh (2 * Real.pi * t)
  linarith

theorem sin_two_pi_mul_nonneg {x : ℝ} (h0 : 0 < x) (h1 : x < 1/2) :
    0 ≤ Real.sin (2 * Real.pi * x) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  nlinarith [Real.pi_pos]

theorem poissonStrip_nonneg {x : ℝ} (h0 : 0 < x) (h1 : x < 1/2) (t : ℝ) :
    0 ≤ poissonStrip x t :=
  div_nonneg (sin_two_pi_mul_nonneg h0 h1) (poissonStrip_denom_pos h0 h1 t).le

theorem continuous_poissonStrip {x : ℝ} (h0 : 0 < x) (_h1 : x < 1/2) :
    Continuous (poissonStrip x) := by
  unfold poissonStrip
  exact continuous_const.div ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub
    continuous_const) fun t => (poissonStrip_denom_pos h0 _h1 t).ne'

/-- `P(x,t) ≤ x · π / sinh²(πt)` for `t ≠ 0`: the kernel of eq. (15) divided by `x` is
dominated by its limit. -/
theorem poissonStrip_le {x : ℝ} (h0 : 0 < x) (_h1 : x < 1/2) {t : ℝ} (ht : t ≠ 0) :
    poissonStrip x t ≤ x * sinhKernel t := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sinh (Real.pi * t) ^ 2 := by
    have : Real.sinh (Real.pi * t) ≠ 0 := by
      rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero hpi.ne' ht
    positivity
  have hden : 2 * Real.sinh (Real.pi * t) ^ 2 ≤
      Real.cosh (2 * Real.pi * t) - Real.cos (2 * Real.pi * x) := by
    have e : Real.cosh (2 * Real.pi * t) = 1 + 2 * Real.sinh (Real.pi * t) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cosh_two_mul, Real.cosh_sq]
      ring
    rw [e]
    linarith [Real.cos_le_one (2 * Real.pi * x)]
  have hsin : Real.sin (2 * Real.pi * x) ≤ 2 * Real.pi * x :=
    (Real.sin_lt (by positivity)).le
  unfold poissonStrip sinhKernel
  calc Real.sin (2 * Real.pi * x) / (Real.cosh (2 * Real.pi * t) - Real.cos (2 * Real.pi * x))
      ≤ (2 * Real.pi * x) / (2 * Real.sinh (Real.pi * t) ^ 2) :=
        div_le_div₀ (by positivity) hsin (by positivity) hden
    _ = x * (Real.pi / Real.sinh (Real.pi * t) ^ 2) := by field_simp

/-! ### From boundary bounds to the derivative at `0` -/

/-- If `F(0) = 1`, `F'(0) = r` is real, and `|F(x)| ≤ e^{x I}` for small `x > 0`, then
`r ≤ I`. -/
theorem deriv_le_of_norm_le_exp {F : ℂ → ℂ} {r J ε : ℝ} (hF0 : F 0 = 1)
    (hd : HasDerivAt F (r : ℂ) 0) (hε : 0 < ε)
    (h : ∀ x : ℝ, 0 < x → x < ε → ‖F x‖ ≤ Real.exp (x * J)) : r ≤ J := by
  have hg : HasDerivAt (fun x : ℝ => (F x).re) r 0 := by
    have := (hd.real_of_complex)
    simpa using this
  have hh : HasDerivAt (fun x : ℝ => Real.exp (x * J)) J 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const J).exp
    simpa using this
  have lg := hg.tendsto_slope_zero_right
  have lh := hh.tendsto_slope_zero_right
  refine le_of_tendsto_of_tendsto lg lh ?_
  have hmem : Set.Ioo (0 : ℝ) ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε
  filter_upwards [hmem] with x hx
  simp only [zero_add, smul_eq_mul, Complex.ofReal_zero, hF0, Complex.one_re, zero_mul,
    Real.exp_zero]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hx.1.le)
  have := (Complex.re_le_norm (F x)).trans (h x hx.1 hx.2)
  linarith

/-! ### The boundary data `u(t) = log ‖e^{-iβtH}‖_{A:C|B}` -/

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The identity from operator-normed matrices to `OrderedOps`, continuous by
finite-dimensionality. -/
def toOrdered : Matrix (A × B × C) (A × B × C) ℂ →L[ℂ] OrderedOps A B C :=
  LinearMap.toContinuousLinearMap (LinearMap.id : Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] _)

theorem norm_toOrdered (X : Matrix (A × B × C) (A × B × C) ℂ) :
    ‖toOrdered (A := A) (B := B) (C := C) X‖ = orderedNorm X := rfl

/-- Norm equivalence: `‖X‖_{A:C|B} ≤ K ‖X‖`. -/
theorem orderedNorm_le_const_mul (X : Matrix (A × B × C) (A × B × C) ℂ) :
    orderedNorm X ≤ ‖toOrdered (A := A) (B := B) (C := C)‖ * ‖X‖ := by
  rw [← norm_toOrdered]; exact ContinuousLinearMap.le_opNorm _ _

theorem continuous_orderedNorm :
    Continuous (orderedNorm : Matrix (A × B × C) (A × B × C) ℂ → ℝ) := by
  have : (orderedNorm : Matrix (A × B × C) (A × B × C) ℂ → ℝ) =
      fun X => ‖toOrdered (A := A) (B := B) (C := C) X‖ := rfl
  rw [this]
  exact continuous_norm.comp (toOrdered (A := A) (B := B) (C := C)).continuous

variable {H : Matrix (A × B × C) (A × B × C) ℂ} (hH : H.IsHermitian) (β : ℝ)

theorem continuous_evol : Continuous (evol hH β) := by
  have h : ∀ t : ℝ, HasDerivAt (fun z : ℂ => epow hH (fun h => -(β * h)) (0 + 1 * z))
      _ (I * t) := fun t => hasDerivAt_epow_affine hH _ 0 1 (I * t)
  have hc : Continuous (fun z : ℂ => epow hH (fun h => -(β * h)) z) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have := (hasDerivAt_epow_affine hH (fun h => -(β * h)) 0 1 z).continuousAt
    simpa using this
  exact hc.comp (continuous_const.mul Complex.continuous_ofReal)

/-- The boundary datum `u(t) = log ‖e^{-iβtH}‖_{A:C|B}`. -/
def logOrdered (t : ℝ) : ℝ := Real.log (orderedNorm (evol hH β t))

variable [Nonempty A] [Nonempty B] [Nonempty C]

theorem one_le_orderedNorm_evol (t : ℝ) : 1 ≤ orderedNorm (evol hH β t) := by
  rw [← opNorm_eq_one_of_isometry (evol_unitary hH β t)]
  exact opNorm_le_orderedNorm _

theorem logOrdered_nonneg (t : ℝ) : 0 ≤ logOrdered hH β t :=
  Real.log_nonneg (one_le_orderedNorm_evol hH β t)

theorem continuous_logOrdered : Continuous (logOrdered hH β) :=
  (continuous_orderedNorm.comp (continuous_evol hH β)).log fun t =>
    (zero_lt_one.trans_le (one_le_orderedNorm_evol hH β t)).ne'

theorem logOrdered_bounded : ∃ K, ∀ t, |logOrdered hH β t| ≤ K := by
  refine ⟨Real.log ‖toOrdered (A := A) (B := B) (C := C)‖, fun t => ?_⟩
  rw [abs_of_nonneg (logOrdered_nonneg hH β t), logOrdered]
  refine Real.log_le_log (zero_lt_one.trans_le (one_le_orderedNorm_evol hH β t)) ?_
  have := orderedNorm_le_const_mul (evol hH β t)
  rwa [opNorm_eq_one_of_isometry (evol_unitary hH β t), mul_one] at this

theorem exp_logOrdered (t : ℝ) : Real.exp (logOrdered hH β t) = orderedNorm (evol hH β t) :=
  Real.exp_log (zero_lt_one.trans_le (one_le_orderedNorm_evol hH β t))

/-! ### Proposition 1 -/

/-- `∫ π / sinh²(πt) · log ‖e^{-iβtH}‖_{A:C|B} dt` as a lower Lebesgue integral. -/
def relaxationIntegral : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (sinhKernel t * logOrdered hH β t)

namespace ConsistentPair

variable (ω : ConsistentPair A B C)

/-- **Proposition 1, for one full-rank consistent pair.** Under the strip
Poisson–Jensen hypothesis, with `H = H_L ⊗ 1 + 1 ⊗ H_R`,
`F⋆ − F_{A:C|B}(ω_AB, ω_BC) ≤ ∫ π / sinh²(πt) log ‖e^{-iβtH}‖_{A:C|B} dt`
(the right side a lower Lebesgue integral, possibly `∞`). -/
theorem prop1_pair (hP : StripPoissonJensen) {HL : Matrix (A × B) (A × B) ℂ}
    {HR : Matrix (B × C) (B × C) ℂ} (hHL : HL.IsHermitian) (hHR : HR.IsHermitian)
    (hsum : H = liftAB C HL + liftBC A HR) :
    ENNReal.ofReal (-Real.log (partition hH β) - ω.medFreeEnergy HL HR β) ≤
      relaxationIntegral hH β := by
  set J := relaxationIntegral hH β
  rcases eq_or_ne J ∞ with hJ | hJ
  · rw [hJ]; exact le_top
  rw [← ENNReal.ofReal_toReal hJ]
  refine ENNReal.ofReal_le_ofReal ?_
  set u := logOrdered hH β
  refine deriv_le_of_norm_le_exp (ω.stripFun_zero hH β)
    (ω.hasDerivAt_stripFun_zero hH β hHL hHR hsum) (by norm_num : (0 : ℝ) < 1/2) ?_
  intro x hx0 hx1
  have hb := hP.bound (ω.stripFun hH β) u (ω.differentiable_stripFun hH β)
    (ω.stripFun_bounded hH β) (continuous_logOrdered hH β) (logOrdered_bounded hH β)
    (fun t => by rw [exp_logOrdered]; exact ω.norm_stripFun_I_mul_le hH β t)
    (fun t => ω.norm_stripFun_half_le_one hH β t) x hx0 hx1
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  -- `∫ P(x,t) u(t) dt ≤ x · J`.
  have hnn : ∀ t, 0 ≤ poissonStrip x t * u t :=
    fun t => mul_nonneg (poissonStrip_nonneg hx0 hx1 t) (logOrdered_nonneg hH β t)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    ((continuous_poissonStrip hx0 hx1).mul (continuous_logOrdered hH β)).aestronglyMeasurable]
  have hle : ∫⁻ t, ENNReal.ofReal (poissonStrip x t * u t) ≤ ENNReal.ofReal x * J := by
    rw [show J = ∫⁻ t, ENNReal.ofReal (sinhKernel t * u t) from rfl,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with t ht
    rw [← ENNReal.ofReal_mul hx0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc poissonStrip x t * u t ≤ (x * sinhKernel t) * u t :=
          mul_le_mul_of_nonneg_right (poissonStrip_le hx0 hx1 ht) (logOrdered_nonneg hH β t)
      _ = x * (sinhKernel t * u t) := by ring
  calc (∫⁻ t, ENNReal.ofReal (poissonStrip x t * u t)).toReal
      ≤ (ENNReal.ofReal x * J).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ) hle
    _ = x * J.toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx0.le]

end ConsistentPair

/-! ### The infimum over full-rank consistent pairs -/

omit [Nonempty B] in
theorem ptrA_smul_one (c : ℂ) :
    ptrA (c • (1 : Matrix (A × B) (A × B) ℂ)) = (c * Fintype.card A) • (1 : Matrix B B ℂ) := by
  ext b b'
  simp only [ptrA_apply, smul_apply, smul_eq_mul]
  by_cases h : b = b'
  · subst h; simp [one_apply, Finset.sum_const, mul_comm]
  · simp [one_apply, h]

omit [Nonempty B] in
theorem ptrC_smul_one (c : ℂ) :
    ptrC (c • (1 : Matrix (B × C) (B × C) ℂ)) = (c * Fintype.card C) • (1 : Matrix B B ℂ) := by
  ext b b'
  simp only [ptrC_apply, smul_apply, smul_eq_mul]
  by_cases h : b = b'
  · subst h; simp [one_apply, Finset.sum_const, mul_comm]
  · simp [one_apply, h]

/-- The maximally mixed consistent pair `1/d_AB`, `1/d_BC`. -/
def maximallyMixed : ConsistentPair A B C where
  ωAB := ((Fintype.card (A × B) : ℂ)⁻¹) • 1
  ωBC := ((Fintype.card (B × C) : ℂ)⁻¹) • 1
  posAB := PosDef.one.smul (by
    have : (0 : ℝ) < (Fintype.card (A × B) : ℝ)⁻¹ := by positivity
    have h := Complex.zero_lt_real.mpr this
    push_cast at h
    exact h)
  posBC := PosDef.one.smul (by
    have : (0 : ℝ) < (Fintype.card (B × C) : ℝ)⁻¹ := by positivity
    have h := Complex.zero_lt_real.mpr this
    push_cast at h
    exact h)
  trace_AB := by
    rw [trace_smul, trace_one]
    have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hB : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Fintype.card_prod, Nat.cast_mul, smul_eq_mul]
    field_simp
  consistent := by
    rw [ptrA_smul_one, ptrC_smul_one, Fintype.card_prod, Fintype.card_prod]
    congr 1
    have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hB : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hC : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    push_cast
    field_simp

/-- `F⋆_{A:C|B}` over full-rank consistent pairs. -/
def medStar (HL : Matrix (A × B) (A × B) ℂ) (HR : Matrix (B × C) (B × C) ℂ) (β : ℝ) : ℝ :=
  ⨅ ω : ConsistentPair A B C, ω.medFreeEnergy HL HR β

/-- **Proposition 1.** Under the strip Poisson–Jensen hypothesis, for `H = H_L ⊗ 1 + 1 ⊗ H_R`
and a finite relaxation integral,
`F⋆ − F⋆_{A:C|B} ≤ ∫ π / sinh²(πt) · log ‖e^{-iβtH}‖_{A:C|B} dt`, the infimum taken over
full-rank consistent pairs. -/
theorem prop1 (hP : StripPoissonJensen) {HL : Matrix (A × B) (A × B) ℂ}
    {HR : Matrix (B × C) (B × C) ℂ} (hHL : HL.IsHermitian) (hHR : HR.IsHermitian)
    (hsum : H = liftAB C HL + liftBC A HR) (hJ : relaxationIntegral hH β ≠ ∞) :
    -Real.log (partition hH β) - medStar HL HR β ≤ (relaxationIntegral hH β).toReal := by
  have hω : ∀ ω : ConsistentPair A B C,
      -Real.log (partition hH β) - (relaxationIntegral hH β).toReal ≤ ω.medFreeEnergy HL HR β := by
    intro ω
    have := (ENNReal.ofReal_le_iff_le_toReal hJ).mp (ω.prop1_pair hH β hP hHL hHR hsum)
    linarith
  have : -Real.log (partition hH β) - (relaxationIntegral hH β).toReal ≤ medStar HL HR β := by
    have : Nonempty (ConsistentPair A B C) := ⟨maximallyMixed⟩
    exact le_ciInf hω
  linarith

end

end Unification.GlobalMarkov
