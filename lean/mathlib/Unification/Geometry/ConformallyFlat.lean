import Unification.Geometry.JetCongruence

/-!
# Every conformally flat metric: exact equilibrium null congruences through every point

`Geometry/ConformalCongruence.lean` constructs the equilibrium null congruences of `e^{2x⁰} η`.
Here the construction is made for `g = e^{2φ} η` with **any** smooth `φ` on `ℝᵈ`, at every point
`p` and every null frame direction `û`: congruences that are exactly null and affinely geodesic on
a neighbourhood of `p` (`ChartEquilibrium`), not only to first order.

**The metric.** `metric φ`: `g = e^{2φ} η`, inverse `e^{−2φ} η`. Its Christoffel symbols are
`Γ^a_{bc} = δ^a_b ∂_c φ + δ^a_c ∂_b φ − η_{bc} η^{aa} ∂_a φ` (`gamma_eq`, computed from
`Geometry.gamma`). The frame field `ê_a = e^{−φ} ∂_a` is orthonormal (`frameField`).

**The rays.** If `η(df, df) = 0` near `p`, then `k = e^{−2φ} η^{-1} df` is null and affinely
geodesic for `g` near `p` (`null_geodesic_of_null_function`): rescaled gradients of `η`-null
functions are null geodesic congruences of `g`, with the affine label rescaled.

**The wave.** `f = −λ (x⁰ + s)`, with `s` a function of the spatial coordinates `ȳ = x̄ − p̄` only:
`s = N / (1 + √(1 + κ N))`, `N = 2 m·ȳ + κ |ȳ|²`, `m` a unit spatial vector and `κ` real (smoothed
where `1 + κ N < 1/2`, so that it is smooth on all of `ℝᵈ`). Near `p`, `2 s + κ s² = N`, so `|∇s| = 1` and
the wave is null (`wave_null`); `∇s(p) = m` and `∂_i ∂_j s(p) = κ (δ_{ij} − m_i m_j)` on spatial
indices (`s_first_at`, `s_second_at`). Reading (no theorem states it): for `κ > 0` the
wavefronts are spheres of radius `1/κ`, for `κ = 0` planes, for `κ < 0` spheres curved the other way;
whether the rays converge or diverge depends also on the sign of `λ`. One formula covers the cases.

**The choice of `κ`.** For `û` at `p`, with `σ = ∂φ(p)`: `m = −û_spatial / û⁰`, `λ = e^{φ(p)} û⁰`
and `κ = (σ·û) / û⁰`. Then the conformal term `δ^a_i (σ·ℓ)` of the velocity gradient cancels the
wavefront curvature on the screen, and the optical map sends every `v ⊥_η û` to a multiple of the
tangent (`cong_screen`: `B v = (κ v⁰ − σ·v) k(p)`). For `φ = x⁰`, `κ = 1`: the focus at unit
distance of `ConformalCongruence`.

**THEOREMS.**
* `gamma_eq`; `ev_deformation`, `ev_acceleration`, `ev_tangentSquare` for `k = e^{−2φ} ℓ`;
  `null_geodesic_of_null_function`.
* `wave_null`, `s_first_at`, `s_second_at`; `cong_tangent`, `cong_screen`.
* `congruences`: an `EquilibriumCongruences (metric φ) x ((frameField φ).at x)` at every `x`.
  For conformally flat metrics the NAMED HYPOTHESIS of `ChartFocusing` is a theorem.
* `deltaA_from_congruence`: `−c dθ/dλ (x) = c û·R̂(x) û` along these exact light rays.
* `conformal_clausius_iff_einstein`: for every smooth `φ` and every smooth conserved symmetric
  frame `T̂`: Clausius with `δA` from the metric's own light rays at every point and every null
  direction ⇔ Einstein's equation for the metric's Ricci tensor, with some `Λ`.

**NOT SHOWN.** A closed form of the Ricci tensor of `e^{2φ} η`: `R̂ = Eᵀ Ric(g) E` is computed from
`Geometry.ricci` and used as it is. The area beyond the first-order expansion, and `c`, as in
`ChartFocusing`.
-/

namespace Unification.Geometry.ConformallyFlat

open Matrix Jacobson
open Unification.Geometry.ConformalFRW (δ eta η_apply δ_self δ_ne eta_sq eta_of_zero eta_of_ne ev_C
  smoothTensors)
open Unification.Geometry.ConformalCongruence (coord ev_coord D_coord spw spw_sq spw_zero spw_eq
  hfun hfun_pos hfun_eq hfun_contDiff grad normSq ev_grad_sq ev_grad_transport germ_D
  sum_mul_δ_left sum_mul_δ_right minkowskiForm_eta null_time_ne_zero eta_mul_spw sum_spw_mul)
open scoped ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} [NeZero d] (φ : Scalar d)

/-! ## The metric `e^{2φ} η` -/

/-- `e^{cφ}` as a smooth scalar. -/
def eφ (c : ℝ) : Scalar d :=
  ⟨fun x => Real.exp (c * φ.val x), (show ContDiff ℝ ∞ (fun x => Real.exp (c * φ.val x)) from
    Real.contDiff_exp.comp (contDiff_const.mul (show ContDiff ℝ ∞ φ.val from φ.property)))⟩

omit [NeZero d] in
theorem ev_eφ (c : ℝ) (x : Vec d) : ev x (eφ φ c) = Real.exp (c * ev x φ) := rfl

omit [NeZero d] in
/-- **THEOREM**. `∂_i e^{cφ} = c e^{cφ} ∂_i φ`. -/
theorem D_eφ (c : ℝ) (i : Fin d) : D i (eφ φ c) = C c * eφ φ c * D i φ := by
  apply Subtype.ext; funext x
  change fderiv ℝ (fun y => Real.exp (c * φ.val y)) x (Pi.single i 1) =
    c * Real.exp (c * φ.val x) * fderiv ℝ φ.val x (Pi.single i 1)
  have hφ : HasFDerivAt φ.val (fderiv ℝ φ.val x) x :=
    ((show ContDiff ℝ ∞ φ.val from φ.property).differentiable (by simp) x).hasFDerivAt
  have h := (Real.hasDerivAt_exp (c * φ.val x)).comp_hasFDerivAt x (hφ.const_mul c)
  rw [show (fun y => Real.exp (c * φ.val y)) = Real.exp ∘ fun y => c * φ.val y from rfl, h.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

omit [NeZero d] in
theorem exp_cancel (x : Vec d) (a b : ℝ) (h : a + b = 0) :
    Real.exp (a * ev x φ) * Real.exp (b * ev x φ) = 1 := by
  rw [← Real.exp_add, ← add_mul, h, zero_mul, Real.exp_zero]

/-- **CONSTRUCTION**. The metric `e^{2φ} η` with inverse `e^{−2φ} η`. -/
def metric : Metric d where
  g a b := eφ φ 2 * C (minkowskiMatrix d a b)
  inv a b := eφ φ (-2) * C (minkowskiMatrix d a b)
  symm a b := by rw [(minkowskiMatrix_isSymm d).apply b a]
  invSymm a b := by rw [(minkowskiMatrix_isSymm d).apply b a]
  inverse := by
    apply Matrix.ext; intro a b
    apply Subtype.ext; funext p
    let A : Tensor d := fun a b => eφ φ 2 * C (minkowskiMatrix d a b)
    let B : Tensor d := fun a b => eφ φ (-2) * C (minkowskiMatrix d a b)
    change ev p ((A * B) a b) = ev p ((1 : Tensor d) a b)
    rw [Matrix.mul_apply, map_sum]
    simp only [A, B, map_mul, ev_eφ, ev_C]
    have hx := exp_cancel φ p 2 (-2) (by norm_num)
    have h : ∀ x : Fin d, Real.exp (2 * ev p φ) * minkowskiMatrix d a x *
        (Real.exp (-2 * ev p φ) * minkowskiMatrix d x b) =
        minkowskiMatrix d a x * minkowskiMatrix d x b := fun x => by
      linear_combination (minkowskiMatrix d a x * minkowskiMatrix d x b) * hx
    rw [Finset.sum_congr rfl fun x _ => h x, ← Matrix.mul_apply, minkowskiMatrix_mul_self]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

omit [NeZero d] in
theorem D_g (i a c : Fin d) :
    D i ((metric φ).g a c) = C 2 * eφ φ 2 * D i φ * C (minkowskiMatrix d a c) := by
  change D i (eφ φ 2 * C (minkowskiMatrix d a c)) = _
  rw [D_mul, D_eφ, D_const, mul_zero, add_zero]

omit [NeZero d] in
/-- **THEOREM** (the Christoffel symbols of `e^{2φ} η`).
`Γ^a_{bc} = δ^a_b ∂_c φ + δ^a_c ∂_b φ − η_{bc} η^{aa} ∂_a φ`. -/
theorem gamma_eq (a b c : Fin d) : gamma (metric φ) a b c =
    C (δ a b) * D c φ + C (δ a c) * D b φ - C (minkowskiMatrix d b c * eta a) * D a φ := by
  apply Subtype.ext; funext p
  change ev p (gamma (metric φ) a b c) = ev p (C (δ a b) * D c φ + C (δ a c) * D b φ -
    C (minkowskiMatrix d b c * eta a) * D a φ)
  simp only [gamma, firstKind, D_g, map_sum, map_mul, map_add, map_sub, ev_C, ev_eφ]
  change ∑ e, Real.exp (-2 * ev p φ) * minkowskiMatrix d a e * _ = _
  rw [Finset.sum_eq_single a]
  · have hx := exp_cancel φ p (-2) 2 (by norm_num)
    simp only [η_apply, δ_self, one_mul]
    have h1 := eta_sq a
    linear_combination (eta a * eta a * (δ a c * ev p (D b φ) + δ a b * ev p (D c φ)) -
      eta a * δ b c * eta b * ev p (D a φ)) * hx +
      (δ a b * ev p (D c φ) + δ a c * ev p (D b φ)) * h1
  · intro e _ he
    simp [η_apply, δ_ne (Ne.symm he)]
  · simp

/-! ## Rescaled fields `k = e^{−2φ} ℓ` -/

/-- `k^a = e^{−2φ} ℓ^a`. -/
def rescale (ℓ : Velocity d) : Velocity d := fun a => eφ φ (-2) * ℓ a

/-- `σ_i = ∂_i φ (x)`. -/
def σ (x : Vec d) (i : Fin d) : ℝ := ev x (D i φ)

omit [NeZero d] in
theorem sum_δ_left' (f : Fin d → ℝ) (a : Fin d) : ∑ b, δ a b * f b = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [δ_ne (Ne.symm hb)]
  · simp

theorem sum_gamma_mul (x : Vec d) (a i : Fin d) (f : Fin d → ℝ) :
    ∑ b, ev x (gamma (metric φ) a i b) * f b =
      δ a i * ∑ b, σ φ x b * f b + σ φ x i * f a - eta i * eta a * σ φ x a * f i := by
  simp only [gamma_eq, map_add, map_sub, map_mul, ev_C, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, η_apply]
  have h1 : ∑ b, δ a i * ev x (D b φ) * f b = δ a i * ∑ b, σ φ x b * f b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by unfold σ; ring
  have h2 : ∑ b, δ a b * ev x (D i φ) * f b = σ φ x i * f a := by
    have := sum_δ_left' (fun b => ev x (D i φ) * f b) a
    unfold σ; rw [← this]; exact Finset.sum_congr rfl fun b _ => by ring
  have h3 : ∑ b, δ i b * eta i * eta a * ev x (D a φ) * f b = eta i * eta a * σ φ x a * f i := by
    have := sum_δ_left' (fun b => eta i * eta a * ev x (D a φ) * f b) i
    unfold σ; rw [← this]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, h3]

/-- **THEOREM**. The velocity gradient of a rescaled field:
`B^a_i = e^{−2φ} (∂_i ℓ^a − ∂_i φ ℓ^a + δ^a_i (∂φ·ℓ) − η_{ii} η^{aa} ℓ^i ∂_a φ)`. -/
theorem ev_deformation (ℓ : Velocity d) (x : Vec d) (a i : Fin d) :
    ev x (deformation (metric φ) (rescale φ ℓ) a i) = Real.exp (-2 * ev x φ) *
      (ev x (D i (ℓ a)) - σ φ x i * ev x (ℓ a) + δ a i * ∑ b, σ φ x b * ev x (ℓ b) -
        eta i * eta a * σ φ x a * ev x (ℓ i)) := by
  simp only [deformation, rescale, D_mul, D_eφ, map_add, map_mul, map_sum, ev_C, ev_eφ]
  rw [sum_gamma_mul φ x a i (fun b => Real.exp (-2 * ev x φ) * ev x (ℓ b))]
  have hs : ∑ b, σ φ x b * (Real.exp (-2 * ev x φ) * ev x (ℓ b)) =
      Real.exp (-2 * ev x φ) * ∑ b, σ φ x b * ev x (ℓ b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [hs]
  unfold σ
  ring

/-- **THEOREM**. The acceleration of a rescaled field:
`k^i ∇_i k^a = e^{−4φ} (ℓ^i ∂_i ℓ^a − η(ℓ, ℓ) η^{aa} ∂_a φ)`. -/
theorem ev_acceleration (ℓ : Velocity d) (x : Vec d) (a : Fin d) :
    ev x (acceleration (metric φ) (rescale φ ℓ) a) =
      Real.exp (-2 * ev x φ) * Real.exp (-2 * ev x φ) *
        ((∑ i, ev x (ℓ i) * ev x (D i (ℓ a))) -
          eta a * σ φ x a * ∑ i, eta i * ev x (ℓ i) * ev x (ℓ i)) := by
  simp only [acceleration, map_sum, map_mul, ev_deformation]
  simp only [rescale, map_mul, ev_eφ]
  have e2 := sum_mul_δ_right (fun i => ev x (ℓ i)) a
  set S := ∑ b, σ φ x b * ev x (ℓ b)
  have : ∀ i, Real.exp (-2 * ev x φ) * ev x (ℓ i) * (Real.exp (-2 * ev x φ) *
      (ev x (D i (ℓ a)) - σ φ x i * ev x (ℓ a) + δ a i * S -
        eta i * eta a * σ φ x a * ev x (ℓ i))) =
      Real.exp (-2 * ev x φ) * Real.exp (-2 * ev x φ) *
        (ev x (ℓ i) * ev x (D i (ℓ a)) - ev x (ℓ a) * (σ φ x i * ev x (ℓ i)) +
          S * (ev x (ℓ i) * δ a i) - eta a * σ φ x a * (eta i * ev x (ℓ i) * ev x (ℓ i))) := by
    intro i; ring
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e2]
  ring

omit [NeZero d] in
/-- **THEOREM**. `g(k, k) = e^{−2φ} η(ℓ, ℓ)`. -/
theorem ev_tangentSquare (ℓ : Velocity d) (x : Vec d) :
    ev x (tangentSquare (metric φ) (rescale φ ℓ)) =
      Real.exp (-2 * ev x φ) * ∑ i, eta i * ev x (ℓ i) * ev x (ℓ i) := by
  simp only [tangentSquare, rescale, map_sum, map_mul, ev_eφ]
  change ∑ a, ∑ b, Real.exp (2 * ev x φ) * minkowskiMatrix d a b * _ * _ = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [η_apply, δ_self]
    have hx := exp_cancel φ x 2 (-2) (by norm_num)
    linear_combination (Real.exp (-2 * ev x φ) * eta a * ev x (ℓ a) * ev x (ℓ a)) * hx
  · intro b _ hb; simp [η_apply, δ_ne (Ne.symm hb)]
  · simp

/-- **THEOREM** (rescaled gradients of `η`-null functions are null geodesic for `e^{2φ} η`). If `η(df, df)` vanishes near `p`,
then `k = e^{−2φ} η^{-1} df` is null and affinely geodesic for `e^{2φ} η` near `p`. -/
theorem null_geodesic_of_null_function {f : Scalar d} {p : Vec d}
    (hN : (normSq f).val =ᶠ[𝓝 p] 0) :
    (tangentSquare (metric φ) (rescale φ (grad f))).val =ᶠ[𝓝 p] 0 ∧
      ∀ a, (acceleration (metric φ) (rescale φ (grad f)) a).val =ᶠ[𝓝 p] 0 := by
  refine ⟨?_, fun a => ?_⟩
  · filter_upwards [hN] with x hx
    change ev x _ = 0
    rw [ev_tangentSquare, ev_grad_sq]
    change _ * (normSq f).val x = 0
    rw [hx]; simp
  · filter_upwards [hN, germ_D hN a] with x hx hdx
    change ev x _ = 0
    rw [ev_acceleration, ev_grad_transport, ev_grad_sq]
    change _ * (eta a / 2 * (D a (normSq f)).val x - eta a * σ φ x a * (normSq f).val x) = 0
    rw [hx, hdx]; simp

/-! ## The wave `f = −λ (x⁰ + s)` -/

section Wave

variable (p : Vec d) (mv : Vec d) (κ : ℝ)

/-- `N = 2 m·ȳ + κ |ȳ|²` on the spatial coordinates `ȳ = x̄ − p̄`. -/
def Nw : Scalar d := ∑ i, C (spw i) * (C (2 * mv i) * yc p i + C κ * (yc p i * yc p i))

/-- `Q = 1 + κ N = |m + κ ȳ|²` (for unit spatial `m`). -/
def Qw : Scalar d := 1 + C κ * Nw p mv κ

/-- `a = √Q`, smoothed where `Q < 1/2` so that it is smooth and positive everywhere. -/
def aw : Scalar d :=
  ⟨fun x => Real.sqrt (hfun ((Qw p mv κ).val x)),
    (show ContDiff ℝ ∞ (fun x => Real.sqrt (hfun ((Qw p mv κ).val x))) from
      (hfun_contDiff.comp (Qw p mv κ).property).sqrt fun _ => (hfun_pos _).ne')⟩

theorem aw_pos (x : Vec d) : 0 < ev x (aw p mv κ) := Real.sqrt_pos.2 (hfun_pos _)

/-- `s = N / (1 + a)`: near `p`, the solution of `2 s + κ s² = N` with `s(p) = 0`. -/
def sw : Scalar d :=
  ⟨fun x => (Nw p mv κ).val x / (1 + (aw p mv κ).val x),
    (show ContDiff ℝ ∞ (fun x => (Nw p mv κ).val x / (1 + (aw p mv κ).val x)) from
      (show ContDiff ℝ ∞ (Nw p mv κ).val from (Nw p mv κ).property).div
        (contDiff_const.add (show ContDiff ℝ ∞ (aw p mv κ).val from (aw p mv κ).property))
        fun x => (by have := aw_pos p mv κ x; change 0 < (aw p mv κ).val x at this; linarith))⟩

theorem sw_mul (x : Vec d) : ev x (sw p mv κ) * (1 + ev x (aw p mv κ)) = ev x (Nw p mv κ) := by
  have := aw_pos p mv κ x
  change (Nw p mv κ).val x / (1 + (aw p mv κ).val x) * (1 + (aw p mv κ).val x) = (Nw p mv κ).val x
  change 0 < (aw p mv κ).val x at this
  field_simp

theorem ev_Nw_self : ev p (Nw p mv κ) = 0 := by simp [Nw, map_sum, ev_yc_self]

theorem ev_Qw_self : ev p (Qw p mv κ) = 1 := by simp [Qw, ev_Nw_self]

/-- `∂_i N = spw_i (2 m_i + 2κ y_i)`. -/
theorem D_Nw (i : Fin d) : D i (Nw p mv κ) = C (spw i) * (C (2 * mv i) + C (2 * κ) * yc p i) := by
  apply Subtype.ext; funext x
  change ev x (D i (Nw p mv κ)) = ev x (C (spw i) * (C (2 * mv i) + C (2 * κ) * yc p i))
  simp only [Nw, map_sum, D_mul, D_const, D_yc, map_add, map_mul, ev_C, zero_mul, zero_add]
  have h : ∀ j, spw j * (2 * mv j * δ j i + κ * (δ j i * ev x (yc p j) + ev x (yc p j) * δ j i)) =
      (spw j * (2 * mv j + 2 * κ * ev x (yc p j))) * δ j i := fun j => by ring
  rw [Finset.sum_congr rfl fun j _ => h j, sum_mul_δ_left (fun j => spw j * (2 * mv j +
    2 * κ * ev x (yc p j))) i]

theorem germ_Q : ∀ᶠ x in 𝓝 p, 1 / 2 < ev x (Qw p mv κ) := by
  have hc : Continuous (Qw p mv κ).val :=
    (show ContDiff ℝ ∞ (Qw p mv κ).val from (Qw p mv κ).property).continuous
  have h12 : (1 / 2 : ℝ) < (Qw p mv κ).val p := by
    change (1 / 2 : ℝ) < ev p (Qw p mv κ); rw [ev_Qw_self]; norm_num
  exact hc.continuousAt.eventually (lt_mem_nhds h12)

theorem aw_sq {x : Vec d} (hx : 1 / 2 < ev x (Qw p mv κ)) :
    ev x (aw p mv κ) * ev x (aw p mv κ) = ev x (Qw p mv κ) := by
  change Real.sqrt (hfun (ev x (Qw p mv κ))) * Real.sqrt (hfun (ev x (Qw p mv κ))) = _
  rw [hfun_eq hx.le, Real.mul_self_sqrt (by linarith)]

/-- Near `p`, `1 + κ s = a`. -/
theorem one_add_κs {x : Vec d} (hx : 1 / 2 < ev x (Qw p mv κ)) :
    1 + κ * ev x (sw p mv κ) = ev x (aw p mv κ) := by
  have ha := aw_pos p mv κ x
  have hsq := aw_sq p mv κ hx
  have hm := sw_mul p mv κ x
  have hQ : ev x (Qw p mv κ) = 1 + κ * ev x (Nw p mv κ) := by simp [Qw]
  have key : (κ * ev x (sw p mv κ) - (ev x (aw p mv κ) - 1)) * (1 + ev x (aw p mv κ)) = 0 := by
    linear_combination κ * hm - hsq - hQ
  have := (mul_eq_zero.1 key).resolve_right (by linarith)
  linarith

/-- **THEOREM** (the eikonal identity near `p`): `2 s + κ s² − N = 0`. -/
theorem s_germ : (C 2 * sw p mv κ + C κ * (sw p mv κ * sw p mv κ) - Nw p mv κ).val =ᶠ[𝓝 p] 0 := by
  filter_upwards [germ_Q p mv κ] with x hx
  change ev x (C 2 * sw p mv κ + C κ * (sw p mv κ * sw p mv κ) - Nw p mv κ) = 0
  have h1 := one_add_κs p mv κ hx
  have hm := sw_mul p mv κ x
  simp only [map_sub, map_add, map_mul, ev_C]
  linear_combination ev x (sw p mv κ) * h1 + hm

/-- Near `p`: `(1 + κ s) ∂_i s = spw_i (m_i + κ y_i)`. -/
def Hw (i : Fin d) : Scalar d :=
  (1 + C κ * sw p mv κ) * D i (sw p mv κ) - C (spw i) * (C (mv i) + C κ * yc p i)

theorem H_germ (i : Fin d) : (Hw p mv κ i).val =ᶠ[𝓝 p] 0 := by
  filter_upwards [germ_D (s_germ p mv κ) i] with x hx
  change ev x (D i (C 2 * sw p mv κ + C κ * (sw p mv κ * sw p mv κ) - Nw p mv κ)) = 0 at hx
  change ev x (Hw p mv κ i) = 0
  simp only [Hw, map_sub, map_add, D_mul, D_const, D_Nw, map_mul, ev_C, zero_mul, zero_add,
    map_one] at hx ⊢
  linear_combination hx / 2

theorem ev_sw_self : ev p (sw p mv κ) = 0 := by
  have := sw_mul p mv κ p
  rw [ev_Nw_self] at this
  have ha := aw_pos p mv κ p
  exact (mul_eq_zero.1 this).resolve_right (by linarith)

/-- **THEOREM**. `∂_i s (p) = spw_i m_i`. -/
theorem s_first_at (i : Fin d) : ev p (D i (sw p mv κ)) = spw i * mv i := by
  have h := (H_germ p mv κ i).self_of_nhds
  change ev p (Hw p mv κ i) = 0 at h
  simp only [Hw, map_sub, map_add, map_mul, ev_C, map_one, ev_sw_self, ev_yc_self] at h
  linarith

/-- **THEOREM**. `∂_j ∂_i s (p) = κ (spw_i δ_{ij} − ∂_i s(p) ∂_j s(p))`. -/
theorem s_second_at (i j : Fin d) :
    ev p (D j (D i (sw p mv κ))) =
      κ * (spw i * δ i j - ev p (D i (sw p mv κ)) * ev p (D j (sw p mv κ))) := by
  have h := partial_zero_of_germ (H_germ p mv κ i) j
  have hD1 : D j (1 : Scalar d) = 0 := D_const j 1
  simp only [Hw, map_sub, map_add, D_mul, D_const, D_yc, map_mul, ev_C, map_one, hD1,
    ev_sw_self, zero_mul, zero_add, mul_zero, add_zero] at h
  linear_combination h

/-- Near `p`: `∂_0 s = 0` and `Σ spw_i (∂_i s)² = 1`, for a unit spatial `m`. -/
theorem s_grad_germ (hm : ∑ i, spw i * (mv i * mv i) = 1) :
    ∀ᶠ x in 𝓝 p, ev x (D 0 (sw p mv κ)) = 0 ∧
      ∑ i, spw i * (ev x (D i (sw p mv κ)) * ev x (D i (sw p mv κ))) = 1 := by
  filter_upwards [germ_Q p mv κ, Filter.eventually_all.2 (H_germ p mv κ)] with x hx hH
  have ha := aw_pos p mv κ x
  have h1 := one_add_κs p mv κ hx
  have hsq := aw_sq p mv κ hx
  set A := ev x (aw p mv κ)
  have hHx : ∀ i, A * ev x (D i (sw p mv κ)) = spw i * (mv i + κ * ev x (yc p i)) := by
    intro i
    have := hH i
    change ev x (Hw p mv κ i) = 0 at this
    simp only [Hw, map_sub, map_add, map_mul, ev_C, map_one] at this
    rw [← h1]; linarith
  refine ⟨?_, ?_⟩
  · have := hHx 0
    rw [spw_zero, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left ha.ne'
  · have hQ : ev x (Qw p mv κ) = ∑ i, spw i * ((mv i + κ * ev x (yc p i)) *
        (mv i + κ * ev x (yc p i))) := by
      simp only [Qw, Nw, map_add, map_one, map_mul, map_sum, ev_C]
      have e : ∀ i, spw i * ((mv i + κ * ev x (yc p i)) * (mv i + κ * ev x (yc p i))) =
          spw i * (mv i * mv i) + κ * (spw i * (2 * mv i * ev x (yc p i) +
            κ * (ev x (yc p i) * ev x (yc p i)))) := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, hm, ← Finset.mul_sum]
    have h2 : A * A * ∑ i, spw i * (ev x (D i (sw p mv κ)) * ev x (D i (sw p mv κ))) = A * A := by
      rw [Finset.mul_sum]
      conv_rhs => rw [hsq, hQ]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hHx i
      have hs := spw_sq i
      calc A * A * (spw i * (ev x (D i (sw p mv κ)) * ev x (D i (sw p mv κ)))) =
          spw i * ((A * ev x (D i (sw p mv κ))) * (A * ev x (D i (sw p mv κ)))) := by ring
        _ = spw i * ((spw i * (mv i + κ * ev x (yc p i))) * (spw i * (mv i + κ * ev x (yc p i)))) := by
          rw [this]
        _ = (spw i * spw i) * spw i * ((mv i + κ * ev x (yc p i)) * (mv i + κ * ev x (yc p i))) := by
          ring
        _ = _ := by rw [hs, hs]
    have hAA : A * A ≠ 0 := by positivity
    exact mul_left_cancel₀ hAA (h2.trans (mul_one (A * A)).symm)

/-- The wave `f = −λ (x⁰ + s)`. -/
def wave (lam : ℝ) : Scalar d := C (-lam) * (coord 0 + sw p mv κ)

theorem D_wave (lam : ℝ) (a : Fin d) :
    D a (wave p mv κ lam) = C (-lam) * (C (δ 0 a) + D a (sw p mv κ)) := by
  simp [wave, D_mul, D_coord, map_add]

/-- **THEOREM**. The wave is null near `p`: `η(df, df) = 0` on a neighbourhood. -/
theorem wave_null (hm : ∑ i, spw i * (mv i * mv i) = 1) (lam : ℝ) :
    (normSq (wave p mv κ lam)).val =ᶠ[𝓝 p] 0 := by
  filter_upwards [s_grad_germ p mv κ hm] with x ⟨h0, hsum⟩
  change ev x (normSq (wave p mv κ lam)) = 0
  set y : Fin d → ℝ := fun i => ev x (D i (sw p mv κ))
  simp only [normSq, D_wave, map_sum, map_mul, map_add, ev_C]
  have term : ∀ a, eta a * (-lam * (δ 0 a + y a)) * (-lam * (δ 0 a + y a)) =
      lam * lam * (spw a * (y a * y a) - δ a 0) := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp only [y] at h0 ⊢; rw [h0]; simp [eta_of_zero, spw_zero]
    · simp [eta_of_ne ha, δ_ne (Ne.symm ha), δ_ne ha, spw, ha]; ring
  rw [Finset.sum_congr rfl fun a _ => term a, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp
  · intro b _ hb; simp [δ_ne hb]
  · simp

end Wave

/-! ## The congruence for `û` at `p` -/

section Congruence

variable (p u : Vec d)

/-- `m = −û_spatial / û⁰`. -/
def mOf (u : Vec d) : Vec d := fun i => -(spw i * u i / u 0)

/-- `κ = (∂φ(p)·û) / û⁰`. -/
def κOf : ℝ := (∑ b, σ φ p b * u b) / u 0

/-- `λ = e^{φ(p)} û⁰`. -/
def lamOf : ℝ := Real.exp (ev p φ) * u 0

/-- **The congruence** for `û` at `p`: `k = e^{−2φ} η^{-1} df`, `f = −λ (x⁰ + s)`. -/
def cong : Velocity d := rescale φ (grad (wave p (mOf u) (κOf φ p u) (lamOf φ p u)))

variable {u}

theorem mOf_unit (hu : IsNull u) : ∑ i, spw i * (mOf u i * mOf u i) = 1 := by
  have h0 := null_time_ne_zero hu
  have : ∀ j, spw j * (mOf u j * mOf u j) = spw j * (u j * u j) / (u 0 * u 0) := by
    intro j; unfold mOf
    have hs := spw_sq j
    field_simp
    linear_combination (u j * u j * (1 + spw j)) * hs
  rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_div, sum_spw_mul]
  have hn : (∑ i, eta i * (u i * u i)) = 0 := by
    rw [← hu.1, minkowskiForm_eta]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hn, zero_add, div_self (mul_ne_zero h0 h0)]

theorem spw_mOf (i : Fin d) : spw i * mOf u i = mOf u i := by
  unfold mOf
  have hs := spw_sq i
  linear_combination (-(u i / u 0)) * hs

/-- `∂_a s (p) = −spw_a û^a / û⁰`. -/
theorem ds_at (i : Fin d) :
    ev p (D i (sw p (mOf u) (κOf φ p u))) = -(spw i * u i / u 0) := by
  rw [s_first_at, spw_mOf]; rfl

/-- `ℓ(p) = e^{φ(p)} û`. -/
theorem ell_at (hu : IsNull u) (a : Fin d) :
    ev p (grad (wave p (mOf u) (κOf φ p u) (lamOf φ p u)) a) = Real.exp (ev p φ) * u a := by
  have h0 := null_time_ne_zero hu
  simp only [grad, D_wave, map_mul, map_add, ev_C, ds_at, lamOf]
  by_cases ha : a = 0
  · subst ha; simp [eta_of_zero, spw_zero, δ]
  · simp [eta_of_ne ha, spw, ha, δ_ne (Ne.symm ha)]; field_simp

theorem exp_half (x : ℝ) : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
  rw [← Real.exp_add]; ring_nf

/-- **THEOREM**. The tangent at `p` is `e^{−φ(p)} û`, the frame vector `û`. -/
theorem cong_tangent (hu : IsNull u) : value p (cong φ p u) = Real.exp (-ev p φ) • u := by
  funext a
  simp only [value, cong, rescale, map_mul, ev_eφ, ell_at φ p hu, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, exp_half]

/-- `∂_i ℓ^a (p)`. -/
theorem dell_at (hu : IsNull u) (a i : Fin d) :
    ev p (D i (grad (wave p (mOf u) (κOf φ p u) (lamOf φ p u)) a)) =
      -(lamOf φ p u * κOf φ p u) * (spw a * δ a i - spw a * u a * (spw i * u i) / (u 0 * u 0)) := by
  have h0 := null_time_ne_zero hu
  simp only [grad, D_mul, D_const, zero_mul, zero_add, D_wave, map_add, map_mul, ev_C]
  rw [s_second_at, ds_at, ds_at]
  have hs := eta_mul_spw a
  field_simp
  linear_combination (-(lamOf φ p u * κOf φ p u)) * (u 0 ^ 2 * δ a i - u a * spw i * u i) * hs

/-- **THEOREM** (zero expansion, shear and twist at `p`). For every `v` with `η(û, v) = 0`, the
optical map sends `v` to `(κ v⁰ − σ·v)` times the tangent `e^{−φ(p)} û`. -/
theorem cong_screen (hu : IsNull u) (v : Vec d) (hv : minkowskiForm u v = 0) :
    atPoint p (deformation (metric φ) (cong φ p u)) *ᵥ v =
      (κOf φ p u * v 0 - ∑ b, σ φ p b * v b) • (Real.exp (-ev p φ) • u) := by
  have h0 := null_time_ne_zero hu
  have hv' : (∑ i, eta i * u i * v i) = 0 := by rw [← minkowskiForm_eta]; exact hv
  have hspw : (∑ i, spw i * u i * v i) = u 0 * v 0 := by
    have := sum_spw_mul (fun i => u i * v i)
    rw [Finset.sum_congr rfl fun i _ => mul_assoc (spw i) (u i) (v i), this,
      Finset.sum_congr rfl fun i _ => (mul_assoc (eta i) (u i) (v i)).symm, hv', zero_add]
  set E := Real.exp (ev p φ)
  set K := κOf φ p u
  have hE : Real.exp (-2 * ev p φ) * E = Real.exp (-ev p φ) := exp_half _
  have hS : (∑ b, σ φ p b * (E * u b)) = E * K * u 0 := by
    unfold K κOf
    rw [← Finset.sum_congr rfl fun b _ => (by ring : E * (σ φ p b * u b) = σ φ p b * (E * u b)),
      ← Finset.mul_sum]
    field_simp
  funext a
  simp only [Matrix.mulVec, dotProduct, atPoint, cong, ev_deformation, ell_at φ p hu,
    dell_at φ p hu, Pi.smul_apply, smul_eq_mul]
  rw [hS]
  unfold lamOf
  have expand : ∀ i, Real.exp (-2 * ev p φ) *
      (-(E * u 0 * K) * (spw a * δ a i - spw a * u a * (spw i * u i) / (u 0 * u 0)) -
        σ φ p i * (E * u a) + δ a i * (E * K * u 0) -
        eta i * eta a * σ φ p a * (E * u i)) * v i =
      Real.exp (-2 * ev p φ) * E * (-(u 0 * K) * spw a * (v i * δ a i) +
        K * spw a * u a / u 0 * (spw i * u i * v i) - u a * (σ φ p i * v i) +
        K * u 0 * (v i * δ a i) - eta a * σ φ p a * (eta i * u i * v i)) := by
    intro i; field_simp; ring
  rw [Finset.sum_congr rfl fun i _ => expand i, ← Finset.mul_sum, hE]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_mul_δ_right (fun i => v i), hspw, hv']
  have hcase : (1 - spw a) * (u 0 * v a - u a * v 0) = 0 := by
    by_cases ha : a = 0
    · subst ha; ring
    · simp [spw, ha]
  field_simp
  linear_combination K * hcase

end Congruence

/-! ## The frame field and the congruences at every point -/

/-- **CONSTRUCTION**. The orthonormal frame field `ê_a = e^{−φ} ∂_a`. -/
def frameField : FrameRegion.FrameField (metric φ) where
  E a b := eφ φ (-1) * C (δ a b)
  orthonormal x := by
    have hE : atPoint x (fun a b => eφ φ (-1) * C (δ a b)) =
        Real.exp (-ev x φ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext a b
      simp only [atPoint, map_mul, ev_eφ, ev_C, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      unfold δ; ring_nf
    have hg : atPoint x (metric φ).g = Real.exp (2 * ev x φ) • minkowskiMatrix d := by
      ext a b
      change ev x (eφ φ 2 * C (minkowskiMatrix d a b)) = _
      rw [map_mul, ev_eφ, ev_C, Matrix.smul_apply, smul_eq_mul]
    rw [hE, hg, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
    have : Real.exp (-ev x φ) * Real.exp (-ev x φ) * Real.exp (2 * ev x φ) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    rw [this, one_smul]

omit [NeZero d] in
theorem frame_mulVec (x u : Vec d) : ((frameField φ).at x).E *ᵥ u = Real.exp (-ev x φ) • u := by
  ext a
  simp only [FrameRegion.FrameField.at, frameField, Matrix.mulVec, dotProduct, atPoint, map_mul,
    ev_eφ, ev_C, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp [δ]
  · intro b _ hb; simp [δ_ne (Ne.symm hb)]
  · simp

omit [NeZero d] in
theorem metricForm_scaled (x u v : Vec d) :
    metricForm (metric φ) x (Real.exp (-ev x φ) • u) v = Real.exp (ev x φ) * minkowskiForm u v := by
  have hg : atPoint x (metric φ).g = Real.exp (2 * ev x φ) • minkowskiMatrix d := by
    ext a b
    change ev x (eφ φ 2 * C (minkowskiMatrix d a b)) = _
    rw [map_mul, ev_eφ, ev_C, Matrix.smul_apply, smul_eq_mul]
  unfold metricForm minkowskiForm
  rw [hg, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- **CONSTRUCTION** (the equilibrium congruences of every conformally flat metric). At every
point `x` and every null frame direction `û`, `cong φ x û` is an exact equilibrium null congruence
of `e^{2φ} η` with tangent `e^{−φ(x)} û`. -/
def congruences (x : Vec d) : EquilibriumCongruences (metric φ) x ((frameField φ).at x) :=
  fun u hu =>
    { k := cong φ x u
      tangent := by rw [cong_tangent φ x hu, frame_mulVec]
      nonzero := by
        rw [frame_mulVec]
        exact smul_ne_zero (Real.exp_pos _).ne' hu.2
      null_near := (null_geodesic_of_null_function φ
        (wave_null x _ _ (mOf_unit hu) _)).1
      geodesic := (null_geodesic_of_null_function φ (wave_null x _ _ (mOf_unit hu) _)).2
      screen_zero := fun v hv => by
        rw [frame_mulVec, metricForm_scaled] at hv
        refine ⟨κOf φ x u * v 0 - ∑ b, σ φ x b * v b, ?_⟩
        rw [frame_mulVec]
        exact cong_screen φ x hu v ((mul_eq_zero.1 hv).resolve_left (Real.exp_pos _).ne') }

/-- **THEOREM** (`δA` from the light rays of a conformally flat metric). At every `x` and every
null `û`, `−c dθ/dλ (x)` along the exact congruence `cong φ x û` is `c û·R̂(x) û`, with `R̂` the
metric's Ricci tensor in the frame `e^{−φ} ∂_a`. -/
theorem deltaA_from_congruence (x : Vec d) (c : ℝ) (u : Vec d) (hu : IsNull u) :
    congruenceDeltaA (congruences φ x) c u = c * (u ⬝ᵥ (FrameRegion.Rhat (frameField φ) x *ᵥ u)) := by
  rw [Geometry.deltaA_from_congruence _ _ _ hu, FrameRegion.at_ricci]

/-- **THEOREM**. The expansion vanishes at `x`. -/
theorem expansion_at (x : Vec d) (u : Vec d) (hu : IsNull u) :
    ev x (expansion (metric φ) (cong φ x u)) = 0 :=
  expansion_zero_chart (congruences φ x u hu)

/-- **THEOREM** (Clausius from the light rays ⇔ Einstein, **every conformally flat metric**). For
every smooth `φ` on `ℝᵈ`, `d ≥ 3`, and every smooth conserved symmetric frame tensor `T̂`:
Clausius `δQ = T_U η δA` on every null frame direction `k` at every point, with `δA = −c dθ/dλ`
along the exact
light-ray congruence `cong φ x k` of `e^{2φ} η`, holds exactly when
`R̂ − ½ (tr R̂) η + Λ η = (2π/ħη) T̂` for some `Λ`, with `R̂` the metric's Ricci tensor in the frame
`e^{−φ} ∂_a`. -/
theorem conformal_clausius_iff_einstein (hd : 3 ≤ d)
    (T : Vec d → Matrix (Fin d) (Fin d) ℝ) (hT : T ∈ smoothTensors d)
    (hdivT : FrameRegion.divF (frameField φ) ⟨T, hT⟩ = 0) (T_symm : ∀ x, (T x).IsSymm)
    (η ħ κ c : ℝ) (η_pos : 0 < η) (ħ_pos : 0 < ħ) (κ_pos : 0 < κ) (c_pos : 0 < c) :
    (∀ x k (_ : IsNull k), (κ * c) * (k ⬝ᵥ (T x *ᵥ k)) = ħ * κ / (2 * Real.pi) * η *
        (-c * ev x (along (cong φ x k) (expansion (metric φ) (cong φ x k))))) ↔
      ∃ Λ : ℝ, ∀ x, FrameRegion.Rhat (frameField φ) x -
        ((1 / 2 : ℝ) * minkowskiTrace (FrameRegion.Rhat (frameField φ) x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant ħ η • T x :=
  congruence_clausius_iff_einstein hd (FrameRegion.geom (frameField φ) T hT hdivT)
    (fun _ => metric φ) (fun x => x) (frameField φ).at (congruences φ)
    (fun x => FrameRegion.at_ricci _ x) T_symm η ħ κ c η_pos ħ_pos κ_pos c_pos

end

end Unification.Geometry.ConformallyFlat

#print axioms Unification.Geometry.ConformallyFlat.eφ
#print axioms Unification.Geometry.ConformallyFlat.ev_eφ
#print axioms Unification.Geometry.ConformallyFlat.D_eφ
#print axioms Unification.Geometry.ConformallyFlat.exp_cancel
#print axioms Unification.Geometry.ConformallyFlat.metric
#print axioms Unification.Geometry.ConformallyFlat.D_g
#print axioms Unification.Geometry.ConformallyFlat.gamma_eq
#print axioms Unification.Geometry.ConformallyFlat.rescale
#print axioms Unification.Geometry.ConformallyFlat.σ
#print axioms Unification.Geometry.ConformallyFlat.sum_δ_left'
#print axioms Unification.Geometry.ConformallyFlat.sum_gamma_mul
#print axioms Unification.Geometry.ConformallyFlat.ev_deformation
#print axioms Unification.Geometry.ConformallyFlat.ev_acceleration
#print axioms Unification.Geometry.ConformallyFlat.ev_tangentSquare
#print axioms Unification.Geometry.ConformallyFlat.null_geodesic_of_null_function
#print axioms Unification.Geometry.ConformallyFlat.Nw
#print axioms Unification.Geometry.ConformallyFlat.Qw
#print axioms Unification.Geometry.ConformallyFlat.aw
#print axioms Unification.Geometry.ConformallyFlat.aw_pos
#print axioms Unification.Geometry.ConformallyFlat.sw
#print axioms Unification.Geometry.ConformallyFlat.sw_mul
#print axioms Unification.Geometry.ConformallyFlat.ev_Nw_self
#print axioms Unification.Geometry.ConformallyFlat.ev_Qw_self
#print axioms Unification.Geometry.ConformallyFlat.D_Nw
#print axioms Unification.Geometry.ConformallyFlat.germ_Q
#print axioms Unification.Geometry.ConformallyFlat.aw_sq
#print axioms Unification.Geometry.ConformallyFlat.one_add_κs
#print axioms Unification.Geometry.ConformallyFlat.s_germ
#print axioms Unification.Geometry.ConformallyFlat.Hw
#print axioms Unification.Geometry.ConformallyFlat.H_germ
#print axioms Unification.Geometry.ConformallyFlat.ev_sw_self
#print axioms Unification.Geometry.ConformallyFlat.s_first_at
#print axioms Unification.Geometry.ConformallyFlat.s_second_at
#print axioms Unification.Geometry.ConformallyFlat.s_grad_germ
#print axioms Unification.Geometry.ConformallyFlat.wave
#print axioms Unification.Geometry.ConformallyFlat.D_wave
#print axioms Unification.Geometry.ConformallyFlat.wave_null
#print axioms Unification.Geometry.ConformallyFlat.mOf
#print axioms Unification.Geometry.ConformallyFlat.κOf
#print axioms Unification.Geometry.ConformallyFlat.lamOf
#print axioms Unification.Geometry.ConformallyFlat.cong
#print axioms Unification.Geometry.ConformallyFlat.mOf_unit
#print axioms Unification.Geometry.ConformallyFlat.spw_mOf
#print axioms Unification.Geometry.ConformallyFlat.ds_at
#print axioms Unification.Geometry.ConformallyFlat.ell_at
#print axioms Unification.Geometry.ConformallyFlat.exp_half
#print axioms Unification.Geometry.ConformallyFlat.cong_tangent
#print axioms Unification.Geometry.ConformallyFlat.dell_at
#print axioms Unification.Geometry.ConformallyFlat.cong_screen
#print axioms Unification.Geometry.ConformallyFlat.frameField
#print axioms Unification.Geometry.ConformallyFlat.frame_mulVec
#print axioms Unification.Geometry.ConformallyFlat.metricForm_scaled
#print axioms Unification.Geometry.ConformallyFlat.congruences
#print axioms Unification.Geometry.ConformallyFlat.deltaA_from_congruence
#print axioms Unification.Geometry.ConformallyFlat.expansion_at
#print axioms Unification.Geometry.ConformallyFlat.conformal_clausius_iff_einstein
