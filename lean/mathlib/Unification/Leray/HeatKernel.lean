import Mathlib

/-!
# The heat kernel on ℝ³: unit mass, `L∞` contraction and the gradient bound

This is step (B1) of the formalisation of Leray's lower bound. The heat kernel on
`Space = EuclideanSpace ℝ (Fin 3)` is `G_s(z) = (4πs)^{-3/2} exp(−‖z‖²/(4s))`.

**THEOREM** (`integral_heatKernel`). `∫ G_s = 1` for `s > 0`.

**THEOREM** (`norm_heatConv_le`). The heat semigroup is an `L∞` contraction: if `‖g y‖ ≤ K` for
all `y`, then `‖∫ G_s(x − y) • g(y) dy‖ ≤ K` for every `x`. No measurability of `g` is needed:
the Bochner integral of a non-measurable integrand is `0`.

**THEOREM** (`integral_norm_fderiv_heatKernel_le`). `∫ ‖∇G_s‖ ≤ 2√2 / √s`.

**THEOREM** (`norm_gradConv_le`). Smoothing: if `‖F y‖ ≤ K` then
`‖∫ (∇G_s(x − y)) (F y) dy‖ ≤ 2√2 K / √s`. This is the bound
`‖e^{sΔ} ∇·F‖_∞ ≤ C s^{-1/2} ‖F‖_∞` without the Leray projector.

The definition of `heatKernel` and the derivative formula `hasFDerivAt_heatKernel` are ported
from OpenAI's Navier–Stokes formalisation, file `NavierStokes/R3/HeatKernel.lean` (Apache
License 2.0), adapted to Lean 4.36. The mass, contraction and gradient bounds are new here.
-/

namespace Unification.Leray

open MeasureTheory Real

noncomputable section

/-- Euclidean three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The heat kernel `G_s(z) = (4πs)^{-3/2} exp(−‖z‖²/(4s))` on ℝ³. -/
def heatKernel (s : ℝ) (z : Space) : ℝ :=
  (4 * π * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (4 * s))

lemma heatKernel_nonneg (s : ℝ) (z : Space) : 0 ≤ heatKernel s z := by
  have h : 0 ≤ (4 * π * s) ^ (-(3 / 2 : ℝ)) := by
    rcases le_or_gt 0 (4 * π * s) with h | h
    · exact Real.rpow_nonneg h _
    · rw [Real.rpow_def_of_neg h]
      -- for `s < 0` the factor is `exp(..) * cos(-3π/2) = 0`
      have : Real.cos (-(3 / 2 : ℝ) * π) = 0 := by
        rw [neg_mul, Real.cos_neg, show (3 / 2 : ℝ) * π = π / 2 + π by ring,
          Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      rw [this, mul_zero]
  exact mul_nonneg h (Real.exp_nonneg _)

lemma heatKernel_pos {s : ℝ} (hs : 0 < s) (z : Space) : 0 < heatKernel s z :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma heatKernel_eq {s : ℝ} (z : Space) :
    heatKernel s z = (4 * π * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * s)) * ‖z‖ ^ 2) := by
  unfold heatKernel; congr 2; ring

lemma continuous_heatKernel (s : ℝ) : Continuous (heatKernel s) := by
  unfold heatKernel; fun_prop

/-- A real Gaussian on a finite-dimensional inner product space is integrable. -/
lemma integrable_gaussian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
    (b := (a : ℂ)) (by simpa using ha) 0 0
  refine h.norm.congr ?_
  filter_upwards with x
  simp only [zero_mul, add_zero]
  rw [show (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_nonneg _)]

lemma integrable_heatKernel {s : ℝ} (hs : 0 < s) : Integrable (heatKernel s) := by
  have h := (integrable_gaussian (V := Space) (a := 1 / (4 * s)) (by positivity)).const_mul
    ((4 * π * s) ^ (-(3 / 2 : ℝ)))
  refine h.congr ?_
  filter_upwards with z
  rw [heatKernel_eq]

lemma finrank_space : Module.finrank ℝ Space = 3 := by simp

/-- **THEOREM**. The heat kernel has unit mass: `∫ G_s = 1` for `s > 0`. -/
theorem integral_heatKernel {s : ℝ} (hs : 0 < s) : ∫ z, heatKernel s z = 1 := by
  simp_rw [heatKernel_eq]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space) (by positivity),
    finrank_space]
  have h4 : 0 < 4 * π * s := by positivity
  rw [show π / (1 / (4 * s)) = 4 * π * s by field_simp, ← Real.rpow_add h4]
  norm_num

/-- **THEOREM**. `∫ G_s(x − y) dy = 1`. -/
theorem integral_heatKernel_sub {s : ℝ} (hs : 0 < s) (x : Space) :
    ∫ y, heatKernel s (x - y) = 1 := by
  rw [integral_sub_left_eq_self (fun z => heatKernel s z), integral_heatKernel hs]

/-- **THEOREM** (`L∞` contraction of the heat semigroup). If `‖g y‖ ≤ K` everywhere, then
`‖∫ G_s(x − y) • g(y) dy‖ ≤ K`. -/
theorem norm_heatConv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s K : ℝ}
    (hs : 0 < s) {g : Space → E} (hg : ∀ y, ‖g y‖ ≤ K) (x : Space) :
    ‖∫ y, heatKernel s (x - y) • g y‖ ≤ K := by
  have hint : Integrable (fun y => heatKernel s (x - y) * K) :=
    ((integrable_heatKernel hs).comp_sub_left x).mul_const K
  calc ‖∫ y, heatKernel s (x - y) • g y‖ ≤ ∫ y, heatKernel s (x - y) * K := by
        refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun y => ?_)
        rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hg y) (heatKernel_nonneg _ _)
    _ = K := by rw [integral_mul_const, integral_heatKernel_sub hs, one_mul]

/-! ## The gradient of the heat kernel -/

/-- The gradient of `G_s` at `z` is `−(G_s(z) / (2s)) ⟨z, ·⟩`. Ported from OpenAI's
`NavierStokes/R3/HeatKernel.lean` (Apache-2.0). -/
theorem hasFDerivAt_heatKernel {s : ℝ} (hs : 0 < s) (z : Space) :
    HasFDerivAt (heatKernel s) ((-(heatKernel s z / (2 * s))) • innerSL ℝ z) z := by
  have he : HasFDerivAt (fun x : Space => -(‖x‖ ^ 2) / (4 * s))
      ((4 * s)⁻¹ • (-((2 : ℝ) • innerSL ℝ z))) z := by
    simpa only [Pi.neg_apply, div_eq_mul_inv, mul_comm, two_smul] using
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg.const_mul ((4 * s)⁻¹)
  refine (he.exp.const_mul ((4 * π * s) ^ (-(3 / 2 : ℝ)))).congr_fderiv ?_
  ext y
  simp only [heatKernel, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul,
    _root_.neg_apply]
  field_simp
  ring

/-- `‖∇G_s(z)‖ = G_s(z) ‖z‖ / (2s)`. -/
theorem norm_fderiv_heatKernel {s : ℝ} (hs : 0 < s) (z : Space) :
    ‖fderiv ℝ (heatKernel s) z‖ = heatKernel s z * ‖z‖ / (2 * s) := by
  rw [(hasFDerivAt_heatKernel hs z).fderiv, norm_smul, innerSL_apply_norm, norm_neg,
    Real.norm_of_nonneg (div_nonneg (heatKernel_nonneg _ _) (by positivity))]
  ring

/-- `‖z‖ ≤ 2 √s exp(‖z‖²/(8s))`. -/
lemma norm_le_gaussian {s : ℝ} (hs : 0 < s) (z : Space) :
    ‖z‖ ≤ 2 * Real.sqrt s * Real.exp (‖z‖ ^ 2 / (8 * s)) := by
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have h1 : 1 + ‖z‖ ^ 2 / (8 * s) ≤ Real.exp (‖z‖ ^ 2 / (8 * s)) := by
    have := Real.add_one_le_exp (‖z‖ ^ 2 / (8 * s)); linarith
  have key : ∀ q > (0 : ℝ), ∀ n : ℝ, n ≤ 2 * q * (1 + n ^ 2 / (8 * q ^ 2)) := by
    intro q hq n
    rw [← sub_nonneg]
    have : 2 * q * (1 + n ^ 2 / (8 * q ^ 2)) - n = ((n - 2 * q) ^ 2 + 4 * q ^ 2) / (4 * q) := by
      field_simp; ring
    rw [this]; positivity
  have h2 : ‖z‖ ≤ 2 * Real.sqrt s * (1 + ‖z‖ ^ 2 / (8 * s)) := by
    have := key _ hq ‖z‖
    rwa [hsq] at this
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- Pointwise: `‖∇G_s(z)‖ ≤ (√s)⁻¹ (4πs)^{-3/2} exp(−‖z‖²/(8s))`. -/
lemma norm_fderiv_heatKernel_le {s : ℝ} (hs : 0 < s) (z : Space) :
    ‖fderiv ℝ (heatKernel s) z‖ ≤
      (Real.sqrt s)⁻¹ * ((4 * π * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (8 * s)) * ‖z‖ ^ 2)) := by
  rw [norm_fderiv_heatKernel hs]
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hc : 0 < (4 * π * s) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  have hz := norm_le_gaussian hs z
  have hexp : Real.exp (-(‖z‖ ^ 2) / (4 * s)) * Real.exp (‖z‖ ^ 2 / (8 * s)) =
      Real.exp (-(1 / (8 * s)) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  unfold heatKernel
  calc (4 * π * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (4 * s)) * ‖z‖ / (2 * s)
      ≤ (4 * π * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (4 * s)) *
          (2 * Real.sqrt s * Real.exp (‖z‖ ^ 2 / (8 * s))) / (2 * s) := by
        gcongr
    _ = (Real.sqrt s)⁻¹ * ((4 * π * s) ^ (-(3 / 2 : ℝ)) *
          (Real.exp (-(‖z‖ ^ 2) / (4 * s)) * Real.exp (‖z‖ ^ 2 / (8 * s)))) := by
        rw [show (2 * s) = 2 * Real.sqrt s * Real.sqrt s by
          rw [mul_assoc, Real.mul_self_sqrt hs.le]]
        field_simp
    _ = _ := by rw [hexp]

lemma integrable_envelope {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : Space => (Real.sqrt s)⁻¹ *
      ((4 * π * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (8 * s)) * ‖z‖ ^ 2))) :=
  ((integrable_gaussian (a := 1 / (8 * s)) (by positivity)).const_mul _).const_mul _

lemma integral_envelope {s : ℝ} (hs : 0 < s) :
    ∫ z : Space, (Real.sqrt s)⁻¹ *
      ((4 * π * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (8 * s)) * ‖z‖ ^ 2)) =
      2 * Real.sqrt 2 / Real.sqrt s := by
  rw [integral_const_mul, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space) (by positivity), finrank_space]
  have h4 : 0 < 4 * π * s := by positivity
  rw [show π / (1 / (8 * s)) = 2 * (4 * π * s) by field_simp; ring,
    Real.mul_rpow (by norm_num) h4.le]
  have hA : (4 * π * s) ^ (-(3 / 2 : ℝ)) * (4 * π * s) ^ ((3 : ℕ) / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add h4]; norm_num
  have h2 : (2 : ℝ) ^ ((3 : ℕ) / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show ((3 : ℕ) / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc (Real.sqrt s)⁻¹ * ((4 * π * s) ^ (-(3 / 2 : ℝ)) *
        ((2 : ℝ) ^ ((3 : ℕ) / 2 : ℝ) * (4 * π * s) ^ ((3 : ℕ) / 2 : ℝ)))
      = (Real.sqrt s)⁻¹ * (2 : ℝ) ^ ((3 : ℕ) / 2 : ℝ) *
          ((4 * π * s) ^ (-(3 / 2 : ℝ)) * (4 * π * s) ^ ((3 : ℕ) / 2 : ℝ)) := by ring
    _ = 2 * Real.sqrt 2 / Real.sqrt s := by rw [hA, h2]; field_simp

lemma continuous_fderiv_heatKernel {s : ℝ} (hs : 0 < s) :
    Continuous (fun z => fderiv ℝ (heatKernel s) z) := by
  have : (fun z => fderiv ℝ (heatKernel s) z) =
      fun z => (-(heatKernel s z / (2 * s))) • innerSL ℝ z :=
    funext fun z => (hasFDerivAt_heatKernel hs z).fderiv
  rw [this]
  have := continuous_heatKernel s
  fun_prop

/-- **THEOREM**. The gradient of the heat kernel has `L¹` norm at most `2√2 / √s`. -/
theorem integral_norm_fderiv_heatKernel_le {s : ℝ} (hs : 0 < s) :
    ∫ z, ‖fderiv ℝ (heatKernel s) z‖ ≤ 2 * Real.sqrt 2 / Real.sqrt s := by
  rw [← integral_envelope hs]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_envelope hs) (Filter.Eventually.of_forall (norm_fderiv_heatKernel_le hs))

lemma integrable_norm_fderiv_heatKernel {s : ℝ} (hs : 0 < s) :
    Integrable (fun z => ‖fderiv ℝ (heatKernel s) z‖) :=
  (integrable_envelope hs).mono' (continuous_fderiv_heatKernel hs).norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [norm_norm]; exact norm_fderiv_heatKernel_le hs z)

/-- **THEOREM** (smoothing of `∇·` by the heat semigroup). If `‖F y‖ ≤ K` everywhere, then
`‖∫ (∇G_s(x − y))(F y) dy‖ ≤ 2√2 K / √s`. -/
theorem norm_gradConv_le {s K : ℝ} (hs : 0 < s) {F : Space → Space} (hF : ∀ y, ‖F y‖ ≤ K)
    (x : Space) :
    ‖∫ y, fderiv ℝ (heatKernel s) (x - y) (F y)‖ ≤ 2 * Real.sqrt 2 / Real.sqrt s * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hF 0)
  have hint : Integrable (fun y => ‖fderiv ℝ (heatKernel s) (x - y)‖ * K) :=
    ((integrable_norm_fderiv_heatKernel hs).comp_sub_left x).mul_const K
  calc ‖∫ y, fderiv ℝ (heatKernel s) (x - y) (F y)‖
      ≤ ∫ y, ‖fderiv ℝ (heatKernel s) (x - y)‖ * K := by
        refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun y => ?_)
        exact ((fderiv ℝ (heatKernel s) (x - y)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hF y) (norm_nonneg _))
    _ = (∫ z, ‖fderiv ℝ (heatKernel s) z‖) * K := by
        rw [integral_mul_const, integral_sub_left_eq_self (fun z => ‖fderiv ℝ (heatKernel s) z‖)]
    _ ≤ 2 * Real.sqrt 2 / Real.sqrt s * K :=
        mul_le_mul_of_nonneg_right (integral_norm_fderiv_heatKernel_le hs) hK

end

end Unification.Leray

#print axioms Unification.Leray.integral_heatKernel
#print axioms Unification.Leray.norm_heatConv_le
#print axioms Unification.Leray.hasFDerivAt_heatKernel
#print axioms Unification.Leray.integral_norm_fderiv_heatKernel_le
#print axioms Unification.Leray.norm_gradConv_le
