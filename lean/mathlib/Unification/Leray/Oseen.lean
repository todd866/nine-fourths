import Unification.Leray.HeatKernel

/-!
# The Oseen bound

This is step (B3) of the formalisation of Leray's lower bound. The Oseen operator
`O_τ[v] = e^{τΔ} P ∇·(v ⊗ v)` is written with the identity `Δ⁻¹ e^{τΔ} = −∫_τ^∞ e^{σΔ} dσ`.
For `P = I − ∇Δ⁻¹∇·`, its `j`-th component is

    O_τ[v]_j(x) = Σ_k ∫ ∂ₖG_τ(x − y) vⱼvₖ(y) dy
                  + Σ_{l,k} ∫_τ^∞ ∫ ∂ⱼ∂ₗ∂ₖG_σ(x − y) vₗvₖ(y) dy dσ.

With `z = x − y` and `v = v(y)`, the contractions are
`Σ_k ∂ₖG_τ(z) vⱼvₖ = −(⟨z, v⟩ / (2τ)) G_τ(z) vⱼ` (`transportIntegrand`) and
`Σ_{l,k} ∂ⱼ∂ₗ∂ₖG_σ(z) vₗvₖ = G_σ(z) [−⟨z, v⟩² zⱼ / (8σ³) + (2⟨z, v⟩ vⱼ + ‖v‖² zⱼ) / (4σ²)]`
(`pressureIntegrand`). `oseenOp` is defined by these formulas.

**THEOREM** (`transportIntegrand_eq`, `pressureIntegrand_eq`). The two integrands are the stated
heat-kernel derivatives: `transportIntegrand τ z v = (∇G_τ(z)·v) v`, and
`⟨pressureIntegrand σ z v, w⟩ = D(z ↦ D²G_σ(z)[v, v])(z)[w]`, the third derivative
`D³G_σ(z)[v, v, w]`.

That `oseenOp τ v` equals `e^{τΔ} P ∇·(v ⊗ v)` (moving the derivatives from `v ⊗ v` onto the
kernel, and the time integral for `Δ⁻¹`) is not proved here. For a solution slice the Duhamel step
(B2) proves what it needs: `KernelIdentities.conv_transport` gives the transport part, and
`Solution.heatConv_gradient_p` (in `Unification.Leray.Pressure`) shows that `G_τ ∗ ∇p` is the
pressure part.

**THEOREM** (`norm_oseenOp_le`). If `‖v(y)‖ ≤ K` everywhere, then for `τ > 0`
`‖O_τ[v](x)‖ ≤ 30√2 τ^{-1/2} K²`. The transport part contributes `2√2 K² / √τ`. The pressure
part is bounded by `∫_τ^∞ 14√2 K² σ^{-3/2} dσ = 28√2 K² τ^{-1/2}`, using
`∫ ‖∂³G_σ‖ ≲ σ^{-3/2}`. No measurability of `v` is needed.
-/

namespace Unification.Leray

open MeasureTheory Set Real

noncomputable section

/-- `Σ_k ∂ₖG_τ(z) vⱼvₖ` as a vector in `j`: `−(⟨z, v⟩ / (2τ)) G_τ(z) v`. -/
def transportIntegrand (τ : ℝ) (z v : Space) : Space :=
  (-(heatKernel τ z * inner ℝ z v / (2 * τ))) • v

/-- `Σ_{l,k} ∂ⱼ∂ₗ∂ₖG_σ(z) vₗvₖ` as a vector in `j`:
`G_σ(z) [−⟨z, v⟩² z / (8σ³) + (2⟨z, v⟩ v + ‖v‖² z) / (4σ²)]`. -/
def pressureIntegrand (σ : ℝ) (z v : Space) : Space :=
  heatKernel σ z • ((-(inner ℝ z v ^ 2) / (8 * σ ^ 3)) • z +
    (1 / (4 * σ ^ 2)) • ((2 * inner ℝ z v) • v + (‖v‖ ^ 2) • z))

/-- The Oseen operator `O_τ[v] = e^{τΔ} P ∇·(v ⊗ v)`, written through the heat kernel. -/
def oseenOp (τ : ℝ) (v : Space → Space) (x : Space) : Space :=
  (∫ y, transportIntegrand τ (x - y) (v y)) +
    ∫ σ in Ioi τ, ∫ y, pressureIntegrand σ (x - y) (v y)

/-! ## The integrands are heat-kernel derivatives -/

/-- The transport integrand is `(∇G_τ(z) · v) v`, that is `Σ_k ∂ₖG_τ(z) vₖ v`. -/
theorem transportIntegrand_eq {τ : ℝ} (hτ : 0 < τ) (z v : Space) :
    transportIntegrand τ z v = (fderiv ℝ (heatKernel τ) z v) • v := by
  rw [(hasFDerivAt_heatKernel hτ z).fderiv, transportIntegrand]
  congr 1
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

lemma fderiv_heatKernel_apply {σ : ℝ} (hσ : 0 < σ) (v : Space) :
    (fun w => fderiv ℝ (heatKernel σ) w v) =
      fun w => (-(2 * σ)⁻¹ * heatKernel σ w) * inner ℝ v w := by
  funext w
  rw [(hasFDerivAt_heatKernel hσ w).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_comm]
  ring

lemma hasFDerivAt_inner_left (v z : Space) :
    HasFDerivAt (fun w : Space => inner ℝ v w) (innerSL ℝ v) z :=
  (innerSL ℝ v).hasFDerivAt

/-- The second directional derivative `D²G_σ(z)[v, v] = G_σ(z) (⟨z, v⟩²/(4σ²) − ‖v‖²/(2σ))`. -/
theorem second_dir_heatKernel {σ : ℝ} (hσ : 0 < σ) (v : Space) :
    (fun z => fderiv ℝ (fun w => fderiv ℝ (heatKernel σ) w v) z v) =
      fun z => heatKernel σ z * (inner ℝ v z ^ 2 / (4 * σ ^ 2) - ‖v‖ ^ 2 / (2 * σ)) := by
  funext z
  rw [fderiv_heatKernel_apply hσ v]
  have hG := (hasFDerivAt_heatKernel hσ z).const_mul (-(2 * σ)⁻¹)
  have h : HasFDerivAt (fun w => (-(2 * σ)⁻¹ * heatKernel σ w) * inner ℝ v w) _ z :=
    hG.mul (hasFDerivAt_inner_left v z)
  rw [h.fderiv]
  simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm z v]
  field_simp
  ring

/-- **THEOREM**. The pressure integrand is the gradient of the second directional derivative:
`D(z ↦ D²G_σ(z)[v, v])(z)[w] = ⟨pressureIntegrand σ z v, w⟩`, that is
`pressureIntegrand σ z v = Σ_{l,k} ∂ⱼ∂ₗ∂ₖG_σ(z) vₗvₖ` in components. -/
theorem pressureIntegrand_eq {σ : ℝ} (hσ : 0 < σ) (z v w : Space) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ (heatKernel σ) w v) z v) z w =
      inner ℝ (pressureIntegrand σ z v) w := by
  rw [second_dir_heatKernel hσ v]
  have hq : HasFDerivAt (fun z : Space => inner ℝ v z ^ 2 / (4 * σ ^ 2) - ‖v‖ ^ 2 / (2 * σ))
      (((2 * inner ℝ v z) / (4 * σ ^ 2)) • innerSL ℝ v) z := by
    have := (((hasFDerivAt_inner_left v z).pow 2).mul_const (4 * σ ^ 2)⁻¹).sub_const
      (‖v‖ ^ 2 / (2 * σ))
    simp only [← div_eq_mul_inv] at this
    convert this using 1
    ext u
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    simp
    ring
  have h : HasFDerivAt
      (fun z => heatKernel σ z * (inner ℝ v z ^ 2 / (4 * σ ^ 2) - ‖v‖ ^ 2 / (2 * σ))) _ z :=
    (hasFDerivAt_heatKernel hσ z).mul hq
  rw [h.fderiv]
  simp only [pressureIntegrand, _root_.add_apply, FunLike.coe_smul,
    Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, inner_add_left,
    RCLike.conj_to_real]
  rw [real_inner_comm z v]
  field_simp
  ring

/-! ## Bounds -/

/-- The Gaussian `(4πσ)^{-3/2} exp(−‖z‖²/(8σ))` with half the decay rate. -/
def gaussHalf (σ : ℝ) (z : Space) : ℝ :=
  (4 * π * σ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (8 * σ)) * ‖z‖ ^ 2)

lemma gaussHalf_nonneg {σ : ℝ} (hσ : 0 < σ) (z : Space) : 0 ≤ gaussHalf σ z :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

lemma integrable_gaussHalf {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussHalf σ) :=
  (integrable_gaussian (V := Space) (a := 1 / (8 * σ)) (by positivity)).const_mul _

lemma integral_gaussHalf {σ : ℝ} (hσ : 0 < σ) : ∫ z, gaussHalf σ z = 2 * Real.sqrt 2 := by
  unfold gaussHalf
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space)
    (by positivity), finrank_space]
  have h4 : 0 < 4 * π * σ := by positivity
  rw [show π / (1 / (8 * σ)) = 2 * (4 * π * σ) by field_simp; ring,
    Real.mul_rpow (by norm_num) h4.le]
  have hA : (4 * π * σ) ^ (-(3 / 2 : ℝ)) * (4 * π * σ) ^ ((3 : ℕ) / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add h4]; norm_num
  have h2 : (2 : ℝ) ^ ((3 : ℕ) / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show ((3 : ℕ) / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc (4 * π * σ) ^ (-(3 / 2 : ℝ)) *
        ((2 : ℝ) ^ ((3 : ℕ) / 2 : ℝ) * (4 * π * σ) ^ ((3 : ℕ) / 2 : ℝ))
      = (2 : ℝ) ^ ((3 : ℕ) / 2 : ℝ) *
          ((4 * π * σ) ^ (-(3 / 2 : ℝ)) * (4 * π * σ) ^ ((3 : ℕ) / 2 : ℝ)) := by ring
    _ = 2 * Real.sqrt 2 := by rw [hA, h2, mul_one]

/-- `G_σ(z) · exp(‖z‖²/(8σ)) = gaussHalf σ z`. -/
lemma heatKernel_mul_exp {σ : ℝ} (hσ : 0 < σ) (z : Space) :
    heatKernel σ z * Real.exp (‖z‖ ^ 2 / (8 * σ)) = gaussHalf σ z := by
  unfold heatKernel gaussHalf
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- `G_σ(z) ‖z‖ ≤ 2 √σ · gaussHalf σ z`. -/
lemma heatKernel_mul_norm_le {σ : ℝ} (hσ : 0 < σ) (z : Space) :
    heatKernel σ z * ‖z‖ ≤ 2 * Real.sqrt σ * gaussHalf σ z := by
  rw [← heatKernel_mul_exp hσ]
  have := mul_le_mul_of_nonneg_left (norm_le_gaussian hσ z) (heatKernel_nonneg σ z)
  linarith [this]

/-- `G_σ(z) ‖z‖³ ≤ 8 (√(3σ))³ · gaussHalf σ z`. -/
lemma heatKernel_mul_norm_cube_le {σ : ℝ} (hσ : 0 < σ) (z : Space) :
    heatKernel σ z * ‖z‖ ^ 3 ≤ 8 * Real.sqrt (3 * σ) ^ 3 * gaussHalf σ z := by
  have h3 : 0 < 3 * σ := by positivity
  have hz := norm_le_gaussian h3 z
  have hcube := pow_le_pow_left₀ (norm_nonneg z) hz 3
  have hexp : (2 * Real.sqrt (3 * σ) * Real.exp (‖z‖ ^ 2 / (8 * (3 * σ)))) ^ 3 =
      8 * Real.sqrt (3 * σ) ^ 3 * Real.exp (‖z‖ ^ 2 / (8 * σ)) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    congr 2
    · norm_num
    · push_cast; field_simp
  rw [hexp] at hcube
  rw [← heatKernel_mul_exp hσ]
  have := mul_le_mul_of_nonneg_left hcube (heatKernel_nonneg σ z)
  linarith [this]

lemma sqrt_three_cube : Real.sqrt 3 ^ 3 ≤ 27 / 5 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs : Real.sqrt 3 ≤ 9 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 := Real.sqrt_nonneg 3
  nlinarith

/-- Pointwise: `‖transportIntegrand τ z v‖ ≤ ‖∇G_τ(z)‖ ‖v‖²`. -/
lemma norm_transportIntegrand_le {τ : ℝ} (hτ : 0 < τ) (z v : Space) :
    ‖transportIntegrand τ z v‖ ≤ ‖fderiv ℝ (heatKernel τ) z‖ * ‖v‖ ^ 2 := by
  rw [norm_fderiv_heatKernel hτ, transportIntegrand, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), abs_of_pos (by positivity : 0 < 2 * τ)]
  have hin := abs_real_inner_le_norm z v
  have hG := heatKernel_nonneg τ z
  have h2τ : 0 < 2 * τ := by positivity
  calc heatKernel τ z * |inner ℝ z v| / (2 * τ) * ‖v‖
      ≤ heatKernel τ z * (‖z‖ * ‖v‖) / (2 * τ) * ‖v‖ := by gcongr
    _ = heatKernel τ z * ‖z‖ / (2 * τ) * ‖v‖ ^ 2 := by ring

/-- Pointwise: `‖pressureIntegrand σ z v‖ ≤ 7 (√σ)⁻³ gaussHalf σ z ‖v‖²`. -/
lemma norm_pressureIntegrand_le {σ : ℝ} (hσ : 0 < σ) (z v : Space) :
    ‖pressureIntegrand σ z v‖ ≤ 7 / Real.sqrt σ ^ 3 * gaussHalf σ z * ‖v‖ ^ 2 := by
  have hG := heatKernel_nonneg σ z
  have hin := abs_real_inner_le_norm z v
  have hq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  set a := ‖z‖
  set b := ‖v‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  -- the bracket is at most `a³ b² / (8σ³) + 3 a b² / (4σ²)`
  have hbr : ‖(-(inner ℝ z v ^ 2) / (8 * σ ^ 3)) • z +
      (1 / (4 * σ ^ 2)) • ((2 * inner ℝ z v) • v + (‖v‖ ^ 2) • z)‖ ≤
      a ^ 3 * b ^ 2 / (8 * σ ^ 3) + 3 * a * b ^ 2 / (4 * σ ^ 2) := by
    have hin2 : inner ℝ z v ^ 2 ≤ (a * b) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hin 2
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by positivity : 0 < 8 * σ ^ 3)]
      calc inner ℝ z v ^ 2 / (8 * σ ^ 3) * a ≤ (a * b) ^ 2 / (8 * σ ^ 3) * a := by gcongr
        _ = _ := by ring
    · rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * σ ^ 2))]
      have h1 : ‖(2 * inner ℝ z v) • v + (‖v‖ ^ 2) • z‖ ≤ 3 * a * b ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg ‖v‖)]
        have : |(2 : ℝ)| * |inner ℝ z v| * b ≤ 2 * (a * b) * b := by
          rw [abs_two]; gcongr
        nlinarith
      calc 1 / (4 * σ ^ 2) * ‖(2 * inner ℝ z v) • v + (‖v‖ ^ 2) • z‖
          ≤ 1 / (4 * σ ^ 2) * (3 * a * b ^ 2) := by gcongr
        _ = _ := by ring
  rw [pressureIntegrand, norm_smul, Real.norm_of_nonneg hG]
  refine (mul_le_mul_of_nonneg_left hbr hG).trans ?_
  -- the moment bounds
  have hm1 := heatKernel_mul_norm_le hσ z
  have hm3 := heatKernel_mul_norm_cube_le hσ z
  have h3s : Real.sqrt (3 * σ) ^ 3 = Real.sqrt 3 ^ 3 * Real.sqrt σ ^ 3 := by
    rw [Real.sqrt_mul (by norm_num), mul_pow]
  rw [h3s] at hm3
  have hgh := gaussHalf_nonneg hσ z
  have hc3 := sqrt_three_cube
  have hσ3 : σ ^ 3 = Real.sqrt σ ^ 6 := by
    calc σ ^ 3 = (Real.sqrt σ ^ 2) ^ 3 := by rw [hsq]
      _ = _ := by ring
  have hσ2 : σ ^ 2 = Real.sqrt σ ^ 4 := by
    calc σ ^ 2 = (Real.sqrt σ ^ 2) ^ 2 := by rw [hsq]
      _ = _ := by ring
  rw [hσ3, hσ2]
  set q := Real.sqrt σ
  have hq3 : 0 < q ^ 3 := by positivity
  -- reduce to the two moment bounds
  have e1 : heatKernel σ z * (a ^ 3 * b ^ 2 / (8 * q ^ 6) + 3 * a * b ^ 2 / (4 * q ^ 4)) =
      (heatKernel σ z * a ^ 3) * (b ^ 2 / (8 * q ^ 6)) +
        (heatKernel σ z * a) * (3 * b ^ 2 / (4 * q ^ 4)) := by ring
  rw [e1]
  have t1 : (heatKernel σ z * a ^ 3) * (b ^ 2 / (8 * q ^ 6)) ≤
      (8 * (Real.sqrt 3 ^ 3 * q ^ 3) * gaussHalf σ z) * (b ^ 2 / (8 * q ^ 6)) :=
    mul_le_mul_of_nonneg_right hm3 (by positivity)
  have t2 : (heatKernel σ z * a) * (3 * b ^ 2 / (4 * q ^ 4)) ≤
      (2 * q * gaussHalf σ z) * (3 * b ^ 2 / (4 * q ^ 4)) :=
    mul_le_mul_of_nonneg_right hm1 (by positivity)
  have e2 : (8 * (Real.sqrt 3 ^ 3 * q ^ 3) * gaussHalf σ z) * (b ^ 2 / (8 * q ^ 6)) +
      (2 * q * gaussHalf σ z) * (3 * b ^ 2 / (4 * q ^ 4)) =
      (Real.sqrt 3 ^ 3 + 3 / 2) / q ^ 3 * gaussHalf σ z * b ^ 2 := by
    field_simp; ring
  have t3 : (Real.sqrt 3 ^ 3 + 3 / 2) / q ^ 3 * gaussHalf σ z * b ^ 2 ≤
      7 / q ^ 3 * gaussHalf σ z * b ^ 2 := by
    gcongr; linarith
  linarith

/-- The transport part: `‖∫ transportIntegrand τ (x − y) (v y) dy‖ ≤ 2√2 K² / √τ`. -/
lemma norm_transport_le {τ K : ℝ} (hτ : 0 < τ) {v : Space → Space} (hv : ∀ y, ‖v y‖ ≤ K)
    (x : Space) :
    ‖∫ y, transportIntegrand τ (x - y) (v y)‖ ≤ 2 * Real.sqrt 2 / Real.sqrt τ * K ^ 2 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hv 0)
  have hint : Integrable (fun y => ‖fderiv ℝ (heatKernel τ) (x - y)‖ * K ^ 2) :=
    ((integrable_norm_fderiv_heatKernel hτ).comp_sub_left x).mul_const _
  calc ‖∫ y, transportIntegrand τ (x - y) (v y)‖
      ≤ ∫ y, ‖fderiv ℝ (heatKernel τ) (x - y)‖ * K ^ 2 := by
        refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun y => ?_)
        refine (norm_transportIntegrand_le hτ _ _).trans ?_
        gcongr; exact hv y
    _ = (∫ z, ‖fderiv ℝ (heatKernel τ) z‖) * K ^ 2 := by
        rw [integral_mul_const,
          integral_sub_left_eq_self (fun z => ‖fderiv ℝ (heatKernel τ) z‖)]
    _ ≤ 2 * Real.sqrt 2 / Real.sqrt τ * K ^ 2 :=
        mul_le_mul_of_nonneg_right (integral_norm_fderiv_heatKernel_le hτ) (sq_nonneg K)

/-- The pressure part at one time: `‖∫ pressureIntegrand σ (x − y) (v y) dy‖ ≤
14√2 K² σ^{-3/2}`. -/
lemma norm_pressure_slice_le {σ K : ℝ} (hσ : 0 < σ) {v : Space → Space}
    (hv : ∀ y, ‖v y‖ ≤ K) (x : Space) :
    ‖∫ y, pressureIntegrand σ (x - y) (v y)‖ ≤ 14 * Real.sqrt 2 * K ^ 2 * σ ^ (-(3 / 2 : ℝ)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hv 0)
  have hq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hint : Integrable (fun y => 7 / Real.sqrt σ ^ 3 * gaussHalf σ (x - y) * K ^ 2) :=
    (((integrable_gaussHalf hσ).comp_sub_left x).const_mul _).mul_const _
  have hrp : σ ^ (-(3 / 2 : ℝ)) = 1 / Real.sqrt σ ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hσ.le, Real.rpow_neg hσ.le]
    norm_num
  calc ‖∫ y, pressureIntegrand σ (x - y) (v y)‖
      ≤ ∫ y, 7 / Real.sqrt σ ^ 3 * gaussHalf σ (x - y) * K ^ 2 := by
        refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun y => ?_)
        refine (norm_pressureIntegrand_le hσ _ _).trans ?_
        have := gaussHalf_nonneg hσ (x - y)
        gcongr; exact hv y
    _ = 7 / Real.sqrt σ ^ 3 * (∫ z, gaussHalf σ z) * K ^ 2 := by
        rw [integral_mul_const, integral_const_mul,
          integral_sub_left_eq_self (fun z => gaussHalf σ z)]
    _ = 14 * Real.sqrt 2 * K ^ 2 * σ ^ (-(3 / 2 : ℝ)) := by
        rw [integral_gaussHalf hσ, hrp]; ring

/-- The pressure part: `‖∫_τ^∞ ∫ pressureIntegrand σ (x − y) (v y) dy dσ‖ ≤ 28√2 K² τ^{-1/2}`. -/
lemma norm_pressure_le {τ K : ℝ} (hτ : 0 < τ) {v : Space → Space} (hv : ∀ y, ‖v y‖ ≤ K)
    (x : Space) :
    ‖∫ σ in Ioi τ, ∫ y, pressureIntegrand σ (x - y) (v y)‖ ≤
      28 * Real.sqrt 2 * K ^ 2 * τ ^ (-(1 / 2 : ℝ)) := by
  have hint : IntegrableOn (fun σ => 14 * Real.sqrt 2 * K ^ 2 * σ ^ (-(3 / 2 : ℝ))) (Ioi τ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hτ).const_mul _
  calc ‖∫ σ in Ioi τ, ∫ y, pressureIntegrand σ (x - y) (v y)‖
      ≤ ∫ σ in Ioi τ, 14 * Real.sqrt 2 * K ^ 2 * σ ^ (-(3 / 2 : ℝ)) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
        intro σ hσ
        exact norm_pressure_slice_le (hτ.trans hσ) hv x
    _ = 28 * Real.sqrt 2 * K ^ 2 * τ ^ (-(1 / 2 : ℝ)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hτ]
        norm_num
        ring

/-- **THEOREM** (the Oseen bound). If `‖v(y)‖ ≤ K` everywhere and `τ > 0`, then
`‖O_τ[v](x)‖ ≤ 30√2 τ^{-1/2} K²`. -/
theorem norm_oseenOp_le {τ K : ℝ} (hτ : 0 < τ) {v : Space → Space} (hv : ∀ y, ‖v y‖ ≤ K)
    (x : Space) :
    ‖oseenOp τ v x‖ ≤ 30 * Real.sqrt 2 * τ ^ (-(1 / 2 : ℝ)) * K ^ 2 := by
  have h1 := norm_transport_le hτ hv x
  have h2 := norm_pressure_le hτ hv x
  have hrp : 1 / Real.sqrt τ = τ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hτ.le, one_div]
  have h1' : ‖∫ y, transportIntegrand τ (x - y) (v y)‖ ≤
      2 * Real.sqrt 2 * K ^ 2 * τ ^ (-(1 / 2 : ℝ)) := by
    rw [← hrp]; calc _ ≤ _ := h1
      _ = _ := by ring
  calc ‖oseenOp τ v x‖ ≤ ‖∫ y, transportIntegrand τ (x - y) (v y)‖ +
        ‖∫ σ in Ioi τ, ∫ y, pressureIntegrand σ (x - y) (v y)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end

end Unification.Leray

#print axioms Unification.Leray.transportIntegrand_eq
#print axioms Unification.Leray.pressureIntegrand_eq
#print axioms Unification.Leray.norm_transport_le
#print axioms Unification.Leray.norm_pressure_le
#print axioms Unification.Leray.norm_oseenOp_le
