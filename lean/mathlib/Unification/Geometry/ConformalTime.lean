import Unification.Geometry.ConformallyFlat

/-!
# The metric `e^{2f(x⁰)} η`: its Ricci tensor for every smooth profile `f`, and a singularity statement

The metric `g = e^{2f(x⁰)} η` on `ℝᵈ`, `f` any smooth function on all of `ℝ` (a `Profile`), as
`ConformallyFlat.metric` with `φ = f(x⁰)`. `x⁰` is a chart label, not a clock: the counts any
registering system keeps along it are read from the metric, never assumed. COMPARISON (textbook
cosmology): the spatially flat Friedmann–Robertson–Walker metric in conformal coordinates, scale
factor `a = e^{f}`. `ConformalFRW` is the case `f = id`.

**THEOREMS (the curvature, computed from `Geometry.gamma` and `Geometry.ricci`).**
* `D_lift`: `∂_i f(x⁰) = δ_{i0} f'(x⁰)`.
* `gamma_eq`: `Γ^a_{bc} = (δ_{b0} δ_{ac} + δ_{c0} δ_{ab} + δ_{a0} η_{bc}) f'`.
* `ricci_eq`: `R_{bt} = (f'' + (d − 2) f'²) η_{bt} + (d − 2)(f'² − f'') δ_{b0} δ_{t0}`.
* `Rhat_eq`: in the frame `ê_a = e^{−f} ∂_a`, `R̂ = e^{−2f}((f'' + (d − 2) f'²) η + (d − 2)(f'² − f'') ê₀ê₀)`.
* `einstein_eq`, `einsteinL_00`, `einsteinL_ii`: `R̂ − ½ (tr_η R̂) η + Λη` has energy entry
  `½ (d − 1)(d − 2) e^{−2f} f'² − Λ` and spatial diagonal entry `−(d − 2) e^{−2f}(f'' + ½ (d − 3) f'²) + Λ`,
  no other entries.
* `null_Rhat`: `k·R̂ k = (d − 2) e^{−2f}(f'² − f'')(k⁰)²` on every `η`-null `k`.

The derivatives are Fréchet derivatives at a point, so `R̂(x)` depends only on the derivatives of `f`
at `x⁰` up to order two (from `Rhat_eq`; not stated as a separate theorem). `WitnessDust.profile_jet`
uses this for profiles that agree on an open interval.

**THEOREM (singularity for the class, `d ≥ 4`).** `no_global_nonneg_matter`: if a frame tensor field
`T` satisfies `R̂ − ½ (tr_η R̂) η + Λη = α T` at every point of `ℝᵈ` with `α > 0`, and `T₀₀ ≥ 0`,
`T₁₁ ≥ 0` everywhere, then `Λ = 0`, `f` is constant and `T = 0`. No member of the class with a
profile smooth on all of `ℝ` carries matter of non-negative energy density and pressure, other than
empty flat space. One-variable inputs: `deriv_eq_zero_of_pos_of_concave` (a positive function on
`ℝ` with `u'' ≤ 0` has `u' = 0`), `no_pos_of_abs_deriv_ge` (no positive function on `ℝ` has
`|w'| ≥ k > 0`). COMPARISON: the Friedmann statement that the scale factor reaches `0` (or diverges) at a finite
conformal label. Hawking–Penrose is a related coordinate-free result, not this one. READING (premise 10): the statement is about the chart. A profile that carries
such matter covers only part of the label line; it says nothing about what registers past the end of
the chart. In `d = 3` it fails: `f = −e^{t}` has `T₀₀, T₁₁ > 0` everywhere (arithmetic, not
formalised).
-/

namespace Unification.Geometry.ConformalTime

open Matrix Jacobson
open Unification.Geometry.ConformalFRW (δ eta η_apply δ_self δ_ne eta_sq eta_of_zero eta_of_ne ev_C
  p0 γr sum_γr_trace sum_γr_γr sum_trace_γr eta_mul_δ_zero)
open scoped ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

/-- A smooth real function of one real variable: the profile `f` of the metric `e^{2f(x⁰)} η`. -/
abbrev Profile := {f : ℝ → ℝ // ContDiff ℝ ∞ f}

/-- The derivative of a profile, again a profile. -/
def Profile.d1 (f : Profile) : Profile := ⟨deriv f.1, (contDiff_infty_iff_deriv.1 f.2).2⟩

theorem Profile.differentiable (f : Profile) : Differentiable ℝ f.1 :=
  (contDiff_infty_iff_deriv.1 f.2).1

variable {d : ℕ} [NeZero d]

/-- The profile read on the label `x⁰`: the smooth scalar `x ↦ f(x⁰)` on `ℝᵈ`. -/
def lift (f : Profile) : Scalar d :=
  ⟨fun x => f.1 (x 0), f.2.comp (p0 (d := d)).contDiff⟩

theorem ev_lift (f : Profile) (x : Vec d) : ev x (lift f) = f.1 (x 0) := rfl

/-- **THEOREM**. `∂_i f(x⁰) = δ_{i0} f'(x⁰)`. -/
theorem D_lift (f : Profile) (i : Fin d) : D i (lift f) = C (δ i 0) * lift f.d1 := by
  apply Subtype.ext; funext x
  change fderiv ℝ (fun y : Vec d => f.1 (y 0)) x (Pi.single i 1) = δ i 0 * deriv f.1 (x 0)
  have h : HasFDerivAt (fun y : Vec d => f.1 (p0 y)) (deriv f.1 (x 0) • (p0 (d := d))) x :=
    (f.differentiable (x 0)).hasDerivAt.comp_hasFDerivAt x (p0 (d := d)).hasFDerivAt
  rw [show (fun y : Vec d => f.1 (y 0)) = fun y => f.1 (p0 y) from rfl, h.fderiv]
  by_cases hi : i = 0
  · subst hi; simp [p0, δ]
  · simp [p0, δ, hi, Ne.symm hi]

/-- The metric `e^{2f(x⁰)} η` (`ConformallyFlat.metric` with `φ = f(x⁰)`). -/
abbrev metric (f : Profile) : Metric d := ConformallyFlat.metric (lift (d := d) f)

/-- **THEOREM** (the Christoffel symbols). `Γ^a_{bc} = (δ_{b0} δ_{ac} + δ_{c0} δ_{ab} + δ_{a0} η_{bc})
f'(x⁰)`: the constant symbols of `e^{2x⁰} η` (`ConformalFRW.gamma_eq`) times `f'`. -/
theorem gamma_eq (f : Profile) (a b c : Fin d) :
    gamma (metric (d := d) f) a b c = C (γr a b c) * lift f.d1 := by
  rw [ConformallyFlat.gamma_eq, D_lift, D_lift, D_lift]
  apply Subtype.ext; funext p
  change ev p (C (δ a b) * (C (δ c 0) * lift f.d1) + C (δ a c) * (C (δ b 0) * lift f.d1) -
    C (minkowskiMatrix d b c * eta a) * (C (δ a 0) * lift f.d1)) = ev p (C (γr a b c) * lift f.d1)
  simp only [map_add, map_sub, map_mul, ev_C, γr]
  have h := eta_mul_δ_zero a
  linear_combination (-(minkowskiMatrix d b c) * ev p (lift f.d1)) * h

theorem D_gamma (f : Profile) (i a b c : Fin d) :
    D i (gamma (metric (d := d) f) a b c) = C (γr a b c * δ i 0) * lift f.d1.d1 := by
  rw [gamma_eq, D_mul, D_const, zero_mul, zero_add, D_lift]
  apply Subtype.ext; funext p
  change ev p (C (γr a b c) * (C (δ i 0) * lift f.d1.d1)) = ev p (C (γr a b c * δ i 0) * lift f.d1.d1)
  simp only [map_mul, ev_C]; ring

theorem γr_zero_left (t b : Fin d) : γr 0 t b = 2 * (δ b 0 * δ t 0) + minkowskiMatrix d b t := by
  have h1 : δ (0 : Fin d) b = δ b 0 := by simp [δ, eq_comm]
  have h2 : δ (0 : Fin d) t = δ t 0 := by simp [δ, eq_comm]
  simp only [γr, h1, h2, δ_self, one_mul, (minkowskiMatrix_isSymm d).apply b t]
  ring

/-- **THEOREM** (the Ricci tensor, computed from `Geometry.ricci`). In the coordinate basis,
`R_{bt} = (f'' + (d − 2) f'²) η_{bt} + (d − 2)(f'² − f'') δ_{b0} δ_{t0}`, evaluated at `x⁰`. -/
theorem ricci_eq (f : Profile) (b t : Fin d) (p : Vec d) :
    ev p (ricci (metric (d := d) f) b t) =
      (f.d1.d1.1 (p 0) + ((d : ℝ) - 2) * f.d1.1 (p 0) ^ 2) * minkowskiMatrix d b t +
        ((d : ℝ) - 2) * (f.d1.1 (p 0) ^ 2 - f.d1.d1.1 (p 0)) * (δ b 0 * δ t 0) := by
  simp only [ricci, riemann, D_gamma]
  simp only [gamma_eq, map_sum, map_add, map_sub, map_mul, ev_C, ev_lift]
  set F := f.d1.1 (p 0)
  set F' := f.d1.d1.1 (p 0)
  have e1 : ∑ a, γr a t b * δ a 0 * F' = F' * γr 0 t b := by
    rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro a _ ha; simp [δ_ne ha]
    · simp
  have e2 : ∑ a, γr a a b * δ t 0 * F' = F' * δ t 0 * ((d : ℝ) * δ b 0) := by
    rw [← sum_γr_trace b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e3 : ∑ a, ∑ e, (γr a a e * F * (γr e t b * F) - γr a t e * F * (γr e a b * F)) =
      F ^ 2 * (∑ a, ∑ e, γr a a e * γr e t b - ∑ a, ∑ e, γr a t e * γr e a b) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3, sum_trace_γr, sum_γr_γr,
    γr_zero_left, (minkowskiMatrix_isSymm d).apply t b]
  ring

/-! ## The frame `ê_a = e^{−f} ∂_a` -/

/-- The orthonormal frame field `ê_a = e^{−f(x⁰)} ∂_a` (`ConformallyFlat.frameField`). -/
abbrev frame (f : Profile) : FrameRegion.FrameField (metric (d := d) f) :=
  ConformallyFlat.frameField (lift f)

theorem frame_E (f : Profile) (a b : Fin d) :
    (frame (d := d) f).E a b = ConformallyFlat.eφ (lift f) (-1) * C (δ a b) := rfl

/-- The matrix `ê₀ ê₀`: entry `δ_{a0} δ_{b0}`. -/
def e00 (d : ℕ) [NeZero d] : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => δ a 0 * δ b 0

omit [NeZero d] in
theorem sum_δ_mul (g : Fin d → ℝ) (a : Fin d) : ∑ c, δ c a * g c = g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc; simp [δ_ne hc]
  · simp

/-- **THEOREM**. The frame components of a coordinate tensor are `e^{−2f}` times its coordinate
components. -/
theorem frame_components (f : Profile) (A : Tensor d) (x : Vec d) (a b : Fin d) :
    atPoint x ((frame (d := d) f).Eᵀ * A * (frame f).E) a b =
      Real.exp (-2 * f.1 (x 0)) * ev x (A a b) := by
  change ev x ((((frame (d := d) f).Eᵀ * A * (frame f).E : Tensor d)) a b) = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frame_E, map_sum, map_mul,
    ConformallyFlat.ev_eφ, ev_C, ev_lift]
  have h : ∀ e, ∑ c, Real.exp (-1 * f.1 (x 0)) * δ c a * ev x (A c e) =
      Real.exp (-1 * f.1 (x 0)) * ev x (A a e) := fun e => by
    rw [← sum_δ_mul (fun c => Real.exp (-1 * f.1 (x 0)) * ev x (A c e)) a]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [h]
  have h2 := ConformalCongruence.sum_mul_δ_left
    (fun e => Real.exp (-1 * f.1 (x 0)) * ev x (A a e) * Real.exp (-1 * f.1 (x 0))) b
  have hx : Real.exp (-2 * f.1 (x 0)) = Real.exp (-1 * f.1 (x 0)) * Real.exp (-1 * f.1 (x 0)) := by
    rw [← Real.exp_add]; ring_nf
  calc _ = ∑ e, Real.exp (-1 * f.1 (x 0)) * ev x (A a e) * Real.exp (-1 * f.1 (x 0)) * δ e b :=
        Finset.sum_congr rfl fun e _ => by ring
    _ = _ := by rw [h2, hx]; ring

/-- `R̂(x)`, the metric's Ricci tensor in the frame `ê_a = e^{−f} ∂_a`. -/
abbrev Rhat (f : Profile) (x : Vec d) : Matrix (Fin d) (Fin d) ℝ := FrameRegion.Rhat (frame f) x

/-- **THEOREM** (the frame Ricci tensor). `R̂ = e^{−2f} ((f'' + (d − 2) f'²) η + (d − 2)(f'² − f'') ê₀ê₀)`. -/
theorem Rhat_eq (f : Profile) (x : Vec d) :
    Rhat (d := d) f x = (Real.exp (-2 * f.1 (x 0)) *
        (f.d1.d1.1 (x 0) + ((d : ℝ) - 2) * f.d1.1 (x 0) ^ 2)) • minkowskiMatrix d +
      (Real.exp (-2 * f.1 (x 0)) * (((d : ℝ) - 2) * (f.d1.1 (x 0) ^ 2 - f.d1.d1.1 (x 0)))) • e00 d := by
  ext a b
  change atPoint x ((frame (d := d) f).Eᵀ * ricci (metric f) * (frame f).E) a b = _
  rw [frame_components, ricci_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e00, Matrix.of_apply]
  ring

omit [NeZero d] in
theorem minkowskiTrace_eta : minkowskiTrace (minkowskiMatrix d) = (d : ℝ) :=
  minkowskiTrace_minkowskiMatrix d

theorem minkowskiTrace_e00 : minkowskiTrace (e00 d) = -1 := by
  rw [minkowskiTrace_eq]
  have : ∑ i ∈ Finset.univ.erase (0 : Fin d), e00 d i i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp [e00, δ_ne (Finset.mem_erase.mp hi).1]
  rw [this]; simp [e00]

theorem minkowskiTrace_comb (c₁ c₂ : ℝ) :
    minkowskiTrace (c₁ • minkowskiMatrix d + c₂ • e00 d) = c₁ * d - c₂ := by
  unfold minkowskiTrace
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul]
  have h1 := minkowskiTrace_eta (d := d)
  have h2 := minkowskiTrace_e00 (d := d)
  unfold minkowskiTrace at h1 h2
  rw [h1, h2, smul_eq_mul, smul_eq_mul]; ring

/-- **THEOREM** (the frame Einstein tensor with a cosmological term).
`R̂ − ½ (tr_η R̂) η + Λ η = Pη η + P₀ ê₀ê₀` with
`Pη = −(d − 2) e^{−2f} (f'' + ½ (d − 3) f'²) + Λ` and `P₀ = (d − 2) e^{−2f} (f'² − f'')`. -/
theorem einstein_eq (f : Profile) (Λ : ℝ) (x : Vec d) :
    Rhat (d := d) f x - ((1 / 2 : ℝ) * minkowskiTrace (Rhat f x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d =
      (-((d : ℝ) - 2) * Real.exp (-2 * f.1 (x 0)) *
          (f.d1.d1.1 (x 0) + ((d : ℝ) - 3) / 2 * f.d1.1 (x 0) ^ 2) + Λ) • minkowskiMatrix d +
        (((d : ℝ) - 2) * Real.exp (-2 * f.1 (x 0)) *
          (f.d1.1 (x 0) ^ 2 - f.d1.d1.1 (x 0))) • e00 d := by
  rw [Rhat_eq, minkowskiTrace_comb]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## Null directions -/

theorem quad_comb (c₁ c₂ : ℝ) (k : Vec d) :
    k ⬝ᵥ ((c₁ • minkowskiMatrix d + c₂ • e00 d) *ᵥ k) = c₁ * minkowskiForm k k + c₂ * k 0 ^ 2 := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, minkowskiForm]
  have h : k ⬝ᵥ (e00 d *ᵥ k) = k 0 ^ 2 := by
    have : e00 d *ᵥ k = fun a => δ a 0 * k 0 := by
      funext a
      simp only [e00, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [δ_ne hb]
      · simp
    rw [this, dotProduct, Finset.sum_eq_single 0]
    · simp only [δ_self]; ring
    · intro b _ hb; simp [δ_ne hb]
    · simp
  rw [h]

/-- **THEOREM** (null directions). For every `η`-null `k`,
`k·R̂(x) k = (d − 2) e^{−2f} (f'² − f'') (k⁰)²`. -/
theorem null_Rhat (f : Profile) (x : Vec d) {k : Vec d} (hk : IsNull k) :
    k ⬝ᵥ (Rhat (d := d) f x *ᵥ k) =
      ((d : ℝ) - 2) * Real.exp (-2 * f.1 (x 0)) * (f.d1.1 (x 0) ^ 2 - f.d1.d1.1 (x 0)) * k 0 ^ 2 := by
  rw [Rhat_eq, quad_comb, hk.1]; ring

/-! ## One-variable facts used for the singularity statement -/

/-- **THEOREM**. A positive function on all of `ℝ` with `u'' ≤ 0` has `u' = 0` everywhere. -/
theorem deriv_eq_zero_of_pos_of_concave {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (hpos : ∀ t, 0 < u t)
    (hconc : ∀ t, deriv (deriv u) t ≤ 0) (t₀ : ℝ) : deriv u t₀ = 0 := by
  have anti : Antitone (deriv u) := antitone_of_deriv_nonpos hu' hconc
  by_contra h
  rcases lt_or_gt_of_ne h with hn | hp
  · set s := u t₀ / (-deriv u t₀) + 1 with hs
    have hs0 : 0 < s := by have := hpos t₀; have : 0 < -deriv u t₀ := by linarith
                           positivity
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope u (show t₀ < t₀ + s by linarith)
      hu.continuous.continuousOn hu.differentiableOn
    have hle : deriv u c ≤ deriv u t₀ := anti hc.1.le
    have hslope : u (t₀ + s) = u t₀ + deriv u c * s := by
      rw [hcd, show t₀ + s - t₀ = s by ring, div_mul_cancel₀ _ hs0.ne']; ring
    have hv : deriv u t₀ * s = -u t₀ + deriv u t₀ := by
      rw [hs]; field_simp
    have := hpos (t₀ + s)
    nlinarith
  · set s := u t₀ / deriv u t₀ + 1 with hs
    have hs0 : 0 < s := by have := hpos t₀; positivity
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope u (show t₀ - s < t₀ by linarith)
      hu.continuous.continuousOn hu.differentiableOn
    have hle : deriv u t₀ ≤ deriv u c := anti hc.2.le
    have hslope : u (t₀ - s) = u t₀ - deriv u c * s := by
      rw [hcd, show t₀ - (t₀ - s) = s by ring, div_mul_cancel₀ _ hs0.ne']; ring
    have hv : deriv u t₀ * s = u t₀ + deriv u t₀ := by
      rw [hs]; field_simp
    have := hpos (t₀ - s)
    nlinarith

/-- **THEOREM**. No positive function on all of `ℝ` has a continuous derivative bounded away from
zero, `|w'| ≥ k > 0`. -/
theorem no_pos_of_abs_deriv_ge {w : ℝ → ℝ} (hw : Differentiable ℝ w) (hc : Continuous (deriv w))
    (hpos : ∀ t, 0 < w t) {k : ℝ} (hk : 0 < k) (hb : ∀ t, k ≤ |deriv w t|) : False := by
  -- the derivative keeps one sign
  have sign : (∀ t, k ≤ deriv w t) ∨ (∀ t, deriv w t ≤ -k) := by
    have hne : ∀ t, deriv w t ≠ 0 := fun t h => by have := hb t; rw [h, abs_zero] at this; linarith
    rcases le_or_gt 0 (deriv w 0) with h0 | h0
    · left; intro t
      have : 0 < deriv w t := by
        by_contra hneg; push Not at hneg
        obtain ⟨c, _, hc0⟩ := intermediate_value_uIcc (a := t) (b := 0) hc.continuousOn
          (show (0 : ℝ) ∈ Set.uIcc (deriv w t) (deriv w 0) from Set.mem_uIcc.2 (Or.inl ⟨hneg, h0⟩))
        exact hne c hc0
      have hb' := hb t; rwa [abs_of_pos this] at hb'
    · right; intro t
      have : deriv w t < 0 := by
        by_contra hneg; push Not at hneg
        obtain ⟨c, _, hc0⟩ := intermediate_value_uIcc (a := t) (b := 0) hc.continuousOn
          (show (0 : ℝ) ∈ Set.uIcc (deriv w t) (deriv w 0) from Set.mem_uIcc.2 (Or.inr ⟨h0.le, hneg⟩))
        exact hne c hc0
      have hb' := hb t; rw [abs_of_neg this] at hb'; linarith
  rcases sign with h | h
  · -- going back: `w(−s) ≤ w(0) − k s`
    set s := w 0 / k + 1
    have hs0 : 0 < s := by have := hpos 0; positivity
    obtain ⟨c, _, hcd⟩ := exists_deriv_eq_slope w (show -s < 0 by linarith)
      hw.continuous.continuousOn hw.differentiableOn
    have h1 : w 0 - w (-s) = deriv w c * s := by
      rw [hcd, show (0 : ℝ) - -s = s by ring, div_mul_cancel₀ _ hs0.ne']
    have h2 : k * s = w 0 + k := by simp only [s]; field_simp
    have := hpos (-s); have := h c
    nlinarith
  · set s := w 0 / k + 1
    have hs0 : 0 < s := by have := hpos 0; positivity
    obtain ⟨c, _, hcd⟩ := exists_deriv_eq_slope w (show 0 < s by linarith)
      hw.continuous.continuousOn hw.differentiableOn
    have h1 : w s - w 0 = deriv w c * s := by
      rw [hcd, show s - (0 : ℝ) = s by ring, div_mul_cancel₀ _ hs0.ne']
    have h2 : k * s = w 0 + k := by simp only [s]; field_simp
    have := hpos s; have := h c
    nlinarith

/-! ## The singularity statement for the class `e^{2f(x⁰)} η` -/

/-- The frame Einstein tensor with a cosmological term, `R̂ − ½ (tr_η R̂) η + Λ η`. -/
abbrev einsteinL (f : Profile) (Λ : ℝ) (x : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  Rhat (d := d) f x - ((1 / 2 : ℝ) * minkowskiTrace (Rhat f x)) • minkowskiMatrix d +
    Λ • minkowskiMatrix d

/-- **THEOREM** (energy density). `(R̂ − ½ tr R̂ η + Λη)₀₀ = ½ (d − 1)(d − 2) e^{−2f} f'² − Λ`. -/
theorem einsteinL_00 (f : Profile) (Λ : ℝ) (x : Vec d) :
    einsteinL (d := d) f Λ x 0 0 =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * Real.exp (-2 * f.1 (x 0)) * f.d1.1 (x 0) ^ 2 - Λ := by
  rw [einsteinL, einstein_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e00, Matrix.of_apply, η_apply,
    δ_self, eta_of_zero]
  ring

/-- **THEOREM** (pressure). For a spatial index `i ≠ 0`,
`(R̂ − ½ tr R̂ η + Λη)ᵢᵢ = −(d − 2) e^{−2f} (f'' + ½ (d − 3) f'²) + Λ`, and the mixed entries vanish. -/
theorem einsteinL_ii (f : Profile) (Λ : ℝ) (x : Vec d) {i : Fin d} (hi : i ≠ 0) :
    einsteinL (d := d) f Λ x i i =
      -((d : ℝ) - 2) * Real.exp (-2 * f.1 (x 0)) *
        (f.d1.d1.1 (x 0) + ((d : ℝ) - 3) / 2 * f.d1.1 (x 0) ^ 2) + Λ := by
  rw [einsteinL, einstein_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e00, Matrix.of_apply, η_apply,
    δ_self, eta_of_ne hi, δ_ne hi]
  ring

theorem exp_neg_two (a : ℝ) : Real.exp (-2 * a) = Real.exp (-a) ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

/-- **THEOREM** (no global smooth conformal-time geometry with non-negative energy and pressure,
`d ≥ 4`). Let `f` be smooth on all of `ℝ`, `α > 0`, `Λ` real, and let a frame tensor field `T` satisfy
the field equation `R̂ − ½ (tr_η R̂) η + Λ η = α T` at every point of `ℝᵈ`, with `R̂` computed from
`e^{2f(x⁰)} η`. If `T₀₀ ≥ 0` and `T₁₁ ≥ 0` everywhere, then `Λ = 0`, `f` is constant and `T = 0`:
the metric is flat and empty.

The proof: for `Λ > 0`, `T₀₀ ≥ 0` gives `|(e^{−f})'| ≥ (2Λ/((d − 1)(d − 2)))^{1/2}` everywhere, which
no positive function on `ℝ` has (`no_pos_of_abs_deriv_ge`). For `Λ ≤ 0`, `T₁₁ ≥ 0` makes
`u = e^{(d − 3) f / 2}` positive with `u'' ≤ 0` on `ℝ`, so `u' = 0`
(`deriv_eq_zero_of_pos_of_concave`). -/
theorem no_global_nonneg_matter (hd : 4 ≤ d) (f : Profile) (Λ α : ℝ) (hα : 0 < α)
    (T : Vec d → Matrix (Fin d) (Fin d) ℝ) (hT : ∀ x, einsteinL f Λ x = α • T x)
    (h00 : ∀ x, 0 ≤ T x 0 0) (h11 : ∀ x, 0 ≤ T x ⟨1, by omega⟩ ⟨1, by omega⟩) :
    Λ = 0 ∧ (∀ t, deriv f.1 t = 0) ∧ ∀ x, T x = 0 := by
  set i1 : Fin d := ⟨1, by omega⟩
  have hi1 : i1 ≠ 0 := by intro h'; have := congrArg Fin.val h'; simp [i1] at this
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  -- the two inequalities, at the point `(t, …, t)`
  have hE0 : ∀ t : ℝ, 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2 * Real.exp (-2 * f.1 t) *
      deriv f.1 t ^ 2 - Λ := fun t => by
    have e := congrFun (congrFun (hT (fun _ => t)) 0) 0
    rw [einsteinL_00, Matrix.smul_apply, smul_eq_mul] at e
    rw [show f.d1.1 = deriv f.1 from rfl] at e
    rw [e]; exact mul_nonneg hα.le (h00 _)
  have hE1 : ∀ t : ℝ, 0 ≤ -((d : ℝ) - 2) * Real.exp (-2 * f.1 t) *
      (deriv (deriv f.1) t + ((d : ℝ) - 3) / 2 * deriv f.1 t ^ 2) + Λ := fun t => by
    have e := congrFun (congrFun (hT (fun _ => t)) i1) i1
    rw [einsteinL_ii f Λ _ hi1, Matrix.smul_apply, smul_eq_mul] at e
    rw [show f.d1.d1.1 = deriv (deriv f.1) from rfl, show f.d1.1 = deriv f.1 from rfl] at e
    rw [e]; exact mul_nonneg hα.le (h11 _)
  have hfd : ∀ t, HasDerivAt f.1 (deriv f.1 t) t := fun t => (f.differentiable t).hasDerivAt
  have hfd' : ∀ t, HasDerivAt (deriv f.1) (deriv (deriv f.1) t) t :=
    fun t => (f.d1.differentiable t).hasDerivAt
  rcases lt_or_ge 0 Λ with hΛ | hΛ
  · exfalso
    set w : ℝ → ℝ := fun t => Real.exp (-f.1 t)
    have hwd : ∀ t, HasDerivAt w (Real.exp (-f.1 t) * -deriv f.1 t) t :=
      fun t => (hfd t).neg.exp
    have hw : Differentiable ℝ w := fun t => (hwd t).differentiableAt
    have hdw : deriv w = fun t => Real.exp (-f.1 t) * -deriv f.1 t := funext fun t => (hwd t).deriv
    have hc : Continuous (deriv w) := by
      rw [hdw]
      exact (Real.continuous_exp.comp f.differentiable.continuous.neg).mul
        f.d1.differentiable.continuous.neg
    set K := 2 * Λ / (((d : ℝ) - 1) * ((d : ℝ) - 2))
    have hdd : 0 < ((d : ℝ) - 1) * ((d : ℝ) - 2) := by nlinarith
    have hK : 0 < K := by positivity
    refine no_pos_of_abs_deriv_ge hw hc (fun t => Real.exp_pos _) (Real.sqrt_pos.2 hK) fun t => ?_
    rw [hdw]
    have hsq : K ≤ (Real.exp (-f.1 t) * -deriv f.1 t) ^ 2 := by
      have := hE0 t
      rw [exp_neg_two] at this
      rw [show K = 2 * Λ / (((d : ℝ) - 1) * ((d : ℝ) - 2)) from rfl, div_le_iff₀ hdd]
      nlinarith
    calc Real.sqrt K ≤ Real.sqrt ((Real.exp (-f.1 t) * -deriv f.1 t) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |Real.exp (-f.1 t) * -deriv f.1 t| := Real.sqrt_sq_eq_abs _
  · set c : ℝ := ((d : ℝ) - 3) / 2
    have hc0 : 0 < c := by simp only [c]; linarith
    set u : ℝ → ℝ := fun t => Real.exp (c * f.1 t)
    have hud : ∀ t, HasDerivAt u (Real.exp (c * f.1 t) * (c * deriv f.1 t)) t :=
      fun t => ((hfd t).const_mul c).exp
    have hdu : deriv u = fun t => Real.exp (c * f.1 t) * (c * deriv f.1 t) :=
      funext fun t => (hud t).deriv
    have hudd : ∀ t, HasDerivAt (deriv u) (Real.exp (c * f.1 t) * (c * deriv f.1 t) *
        (c * deriv f.1 t) + Real.exp (c * f.1 t) * (c * deriv (deriv f.1) t)) t := fun t => by
      rw [hdu]; exact (hud t).mul ((hfd' t).const_mul c)
    have hu : Differentiable ℝ u := fun t => (hud t).differentiableAt
    have hu' : Differentiable ℝ (deriv u) := fun t => (hudd t).differentiableAt
    have hconc : ∀ t, deriv (deriv u) t ≤ 0 := fun t => by
      rw [(hudd t).deriv]
      have h1 := hE1 t
      have hex := Real.exp_pos (-2 * f.1 t)
      have hneg : deriv (deriv f.1) t + c * deriv f.1 t ^ 2 ≤ 0 := by
        by_contra hpos; push Not at hpos
        have : 0 < ((d : ℝ) - 2) * Real.exp (-2 * f.1 t) *
            (deriv (deriv f.1) t + c * deriv f.1 t ^ 2) := by
          have : (0 : ℝ) < (d : ℝ) - 2 := by linarith
          positivity
        linarith
      have hu0 := Real.exp_pos (c * f.1 t)
      have : Real.exp (c * f.1 t) * (c * deriv f.1 t) * (c * deriv f.1 t) +
          Real.exp (c * f.1 t) * (c * deriv (deriv f.1) t) =
          (Real.exp (c * f.1 t) * c) * (deriv (deriv f.1) t + c * deriv f.1 t ^ 2) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    have hF : ∀ t, deriv f.1 t = 0 := fun t => by
      have := deriv_eq_zero_of_pos_of_concave hu hu' (fun t => Real.exp_pos _) hconc t
      rw [hdu] at this
      have hne : Real.exp (c * f.1 t) * c ≠ 0 := by positivity
      have : Real.exp (c * f.1 t) * c * deriv f.1 t = 0 := by rw [← this]; ring
      exact (mul_eq_zero.1 this).resolve_left hne
    have hF' : ∀ t, deriv (deriv f.1) t = 0 := fun t => by
      rw [show deriv f.1 = fun _ => 0 from funext hF]; simp
    have hΛ0 : Λ = 0 := by
      have := hE1 0
      rw [hF, hF'] at this
      linarith
    refine ⟨hΛ0, hF, fun x => ?_⟩
    have e := hT x
    rw [einsteinL, einstein_eq, show f.d1.1 = deriv f.1 from rfl,
      show f.d1.d1.1 = deriv (deriv f.1) from rfl, hF, hF', hΛ0] at e
    have : α • T x = 0 := by rw [← e]; simp
    exact (smul_eq_zero.1 this).resolve_left hα.ne'

end

end Unification.Geometry.ConformalTime

#print axioms Unification.Geometry.ConformalTime.Profile
#print axioms Unification.Geometry.ConformalTime.Profile.d1
#print axioms Unification.Geometry.ConformalTime.Profile.differentiable
#print axioms Unification.Geometry.ConformalTime.lift
#print axioms Unification.Geometry.ConformalTime.ev_lift
#print axioms Unification.Geometry.ConformalTime.D_lift
#print axioms Unification.Geometry.ConformalTime.metric
#print axioms Unification.Geometry.ConformalTime.gamma_eq
#print axioms Unification.Geometry.ConformalTime.D_gamma
#print axioms Unification.Geometry.ConformalTime.γr_zero_left
#print axioms Unification.Geometry.ConformalTime.ricci_eq
#print axioms Unification.Geometry.ConformalTime.frame
#print axioms Unification.Geometry.ConformalTime.frame_E
#print axioms Unification.Geometry.ConformalTime.e00
#print axioms Unification.Geometry.ConformalTime.sum_δ_mul
#print axioms Unification.Geometry.ConformalTime.frame_components
#print axioms Unification.Geometry.ConformalTime.Rhat
#print axioms Unification.Geometry.ConformalTime.Rhat_eq
#print axioms Unification.Geometry.ConformalTime.minkowskiTrace_eta
#print axioms Unification.Geometry.ConformalTime.minkowskiTrace_e00
#print axioms Unification.Geometry.ConformalTime.minkowskiTrace_comb
#print axioms Unification.Geometry.ConformalTime.einstein_eq
#print axioms Unification.Geometry.ConformalTime.quad_comb
#print axioms Unification.Geometry.ConformalTime.null_Rhat
#print axioms Unification.Geometry.ConformalTime.deriv_eq_zero_of_pos_of_concave
#print axioms Unification.Geometry.ConformalTime.no_pos_of_abs_deriv_ge
#print axioms Unification.Geometry.ConformalTime.einsteinL
#print axioms Unification.Geometry.ConformalTime.einsteinL_00
#print axioms Unification.Geometry.ConformalTime.einsteinL_ii
#print axioms Unification.Geometry.ConformalTime.exp_neg_two
#print axioms Unification.Geometry.ConformalTime.no_global_nonneg_matter
