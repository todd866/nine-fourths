import Unification.Geometry.ChartFocusing
import Unification.Geometry.ConformalFRW
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The light rays of `g = e^{2x⁰} η`: an equilibrium congruence through every point

`Geometry.ChartFocusing` proves Raychaudhuri focusing in any chart and builds a local horizon whose
area change is read from equilibrium null congruences (`congruenceHorizon`). For a general metric
the congruences are a NAMED HYPOTHESIS (`EquilibriumCongruences`). Here they are constructed for the
metric of `ConformalFRW`, at every point `p` and every null frame direction `û`.

**The construction.** Null rays of `η` are null rays of `e^{2x⁰} η`, with the affine label
rescaled: if `η(dφ, dφ) = 0` near `p` then `k = e^{−2x⁰} η^{-1} dφ` is null and affinely geodesic
for `g` near `p` (`null_geodesic_of_null_function`; from `ev_acceleration`, `ev_tangentSquare` and
the symmetry of second derivatives). Equilibrium needs more than a null geodesic: the optical map
must vanish on the screen at `p`. (Not formalised: for a plane wave `ℓ` constant, the expansion for
`g` at `p` is `(d − 2) e^{−2p⁰} ℓ⁰ ≠ 0`, so plane waves are not used.) The wave used is
`φ = −λ (x⁰ + r̃)`, `r̃` the spatial distance to a focus `q` at unit coordinate distance from `p`
along the ray (`focus`), smoothed far from `p` so that it is a smooth scalar on all of `ℝᵈ`
(`rdist`, equal to the distance where `|x − q|² ≥ 1/2`). Its rays converge on `q`, and at unit
distance their convergence cancels the conformal term exactly: the optical map vanishes on the
screen (`cong_screen`).

**THEOREMS.**
* `not_normalAt`: the chart is normal nowhere, so the normal-chart focusing theorem does not apply.
* `ev_deformation`, `ev_acceleration`, `ev_tangentSquare`: the velocity gradient, acceleration and
  norm of `k = e^{−2x⁰} ℓ`, from the computed Christoffel symbols.
* `null_geodesic_of_null_function`: gradients of null functions give null geodesics of `g`.
* `wave_null`, `rdist_first`, `rdist_second`: the wave is null near `p`; the first and second
  derivatives of `r̃` at `p`, derived from `r̃² = |x − q|²` near `p`.
* `cong_tangent`, `cong_deformation`, `cong_screen`: the tangent at `p` is `e^{−p⁰} û` (the
  frame vector `û`), the velocity gradient in closed form, and `B v = 0` for every `v ⊥_η û`.
* `congruence`: an `EquilibriumCongruences (metric d) p (frame p)` at every `p`.
* `frame_ricci`: the frame Ricci tensor is `R̂(p)` of `ConformalFRW`.
* `deltaA_from_congruence`, `focusing_eq`: `−c dθ/dλ (p) = c û·R̂(p) û` for every null `û`.
* `expansion_at`: `θ(p) = 0`.

**NOT SHOWN.** The area of a cross section of the pencil beyond the order used: `δA` is the
integral over the pencil of the first-order expansion `θ(p) + λ dθ/dλ(p)`
(`Geometry.integrated_area_chart`); the `O(λ²)` remainder of `θ` along the rays is not bounded.
`c`, the pencil weight `∫(−λ) dλ dA`, is a positive constant of the construction, as in Jacobson.
-/

namespace Unification.Geometry.ConformalCongruence

open Matrix Jacobson Unification.Geometry.ConformalFRW
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ} [NeZero d]

/-! ## Rescaled fields `k = e^{−2x⁰} ℓ` -/

/-- `k^a = e^{−2x⁰} ℓ^a`. -/
def rescale (ℓ : Velocity d) : Velocity d := fun a => expS (-2) * ℓ a

theorem sum_γr_mul (a i : Fin d) (f : Fin d → ℝ) :
    ∑ b, γr a i b * f b = δ i 0 * f a + δ a i * f 0 + δ a 0 * eta i * f i := by
  simp only [γr, η_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [δ_ne (Ne.symm hb)]
    · simp
  · rw [Finset.sum_eq_single 0]
    · simp [δ]
    · intro b _ hb; simp [δ_ne hb]
    · simp
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [δ_ne (Ne.symm hb)]
    · simp

/-- **THEOREM**. The velocity gradient of a rescaled field:
`B^a_i = e^{−2x⁰} (∂_i ℓ^a − δ_{i0} ℓ^a + δ_{ai} ℓ^0 + δ_{a0} η_{ii} ℓ^i)`. -/
theorem ev_deformation (ℓ : Velocity d) (x : Vec d) (a i : Fin d) :
    ev x (deformation (metric d) (rescale ℓ) a i) = Real.exp (-2 * x 0) *
      (ev x (D i (ℓ a)) - δ i 0 * ev x (ℓ a) + δ a i * ev x (ℓ 0) +
        δ a 0 * eta i * ev x (ℓ i)) := by
  simp only [deformation, rescale, gamma_eq, D_mul, D_expS, map_add, map_sum, map_mul, ev_C,
    ev_expS]
  have h := sum_γr_mul a i (fun b => Real.exp (-2 * x 0) * ev x (ℓ b))
  rw [h]
  ring

omit [NeZero d] in
theorem sum_mul_δ_left (f : Fin d → ℝ) (j : Fin d) : ∑ i, f i * δ i j = f j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [δ_ne hb]
  · simp

omit [NeZero d] in
theorem sum_mul_δ_right (f : Fin d → ℝ) (j : Fin d) : ∑ i, f i * δ j i = f j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [δ_ne (Ne.symm hb)]
  · simp

/-- **THEOREM**. The acceleration of a rescaled field:
`k^i ∇_i k^a = e^{−4x⁰} (ℓ^i ∂_i ℓ^a + δ_{a0} η(ℓ, ℓ))`. -/
theorem ev_acceleration (ℓ : Velocity d) (x : Vec d) (a : Fin d) :
    ev x (acceleration (metric d) (rescale ℓ) a) =
      Real.exp (-2 * x 0) * Real.exp (-2 * x 0) *
        ((∑ i, ev x (ℓ i) * ev x (D i (ℓ a))) +
          δ a 0 * ∑ i, eta i * ev x (ℓ i) * ev x (ℓ i)) := by
  simp only [acceleration, map_sum, map_mul, ev_deformation]
  simp only [rescale, map_mul, ev_expS]
  have e1 := sum_mul_δ_left (fun i => ev x (ℓ i)) 0
  have e2 := sum_mul_δ_right (fun i => ev x (ℓ i)) a
  have : ∀ i, Real.exp (-2 * x 0) * ev x (ℓ i) * (Real.exp (-2 * x 0) *
      (ev x (D i (ℓ a)) - δ i 0 * ev x (ℓ a) + δ a i * ev x (ℓ 0) +
        δ a 0 * eta i * ev x (ℓ i))) =
      Real.exp (-2 * x 0) * Real.exp (-2 * x 0) *
        (ev x (ℓ i) * ev x (D i (ℓ a)) - ev x (ℓ a) * (ev x (ℓ i) * δ i 0) +
          ev x (ℓ 0) * (ev x (ℓ i) * δ a i) + δ a 0 * (eta i * ev x (ℓ i) * ev x (ℓ i))) := by
    intro i; ring
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2]
  ring

/-- **THEOREM**. `g(k, k) = e^{−2x⁰} η(ℓ, ℓ)` for a rescaled field. -/
theorem ev_tangentSquare (ℓ : Velocity d) (x : Vec d) :
    ev x (tangentSquare (metric d) (rescale ℓ)) =
      Real.exp (-2 * x 0) * ∑ i, eta i * ev x (ℓ i) * ev x (ℓ i) := by
  simp only [tangentSquare, rescale, map_sum, map_mul, ev_expS]
  change ∑ a, ∑ b, Real.exp (2 * x 0) * minkowskiMatrix d a b * _ * _ = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [η_apply, δ_self]
    have hx : Real.exp (2 * x 0) * Real.exp (-2 * x 0) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (Real.exp (-2 * x 0) * eta a * ev x (ℓ a) * ev x (ℓ a)) * hx
  · intro b _ hb; simp [η_apply, δ_ne (Ne.symm hb)]
  · simp

/-- **THEOREM**. The chart of `e^{2x⁰} η` is normal at no point (`∂₀ g₀₀ = −2 e^{2x⁰} ≠ 0`), so
`Geometry.raychaudhuri_focusing`, which needs `NormalAt`, does not apply in it; the chart version
`raychaudhuri_focusing_chart` does. -/
theorem not_normalAt (p : Vec d) : ¬ NormalAt (metric d) p := by
  intro n
  have h := n.dg_zero 0 0 0
  rw [D_g, map_mul, map_mul, ev_C, ev_C, ev_expS] at h
  simp [δ, minkowskiMatrix] at h

/-! ## Gradients of null functions -/

/-- `ℓ^a = η^{aa} ∂_a φ`. -/
def grad (φ : Scalar d) : Velocity d := fun a => C (eta a) * D a φ

/-- `η(dφ, dφ) = η^{ii} ∂_i φ ∂_i φ`. -/
def normSq (φ : Scalar d) : Scalar d := ∑ i, C (eta i) * D i φ * D i φ

omit [NeZero d] in
theorem ev_grad_sq (φ : Scalar d) (x : Vec d) :
    (∑ i, eta i * ev x (grad φ i) * ev x (grad φ i)) = ev x (normSq φ) := by
  simp only [grad, normSq, map_sum, map_mul, ev_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := eta_sq i
  linear_combination (eta i * ev x (D i φ) * ev x (D i φ)) * this

omit [NeZero d] in
/-- **THEOREM**. A gradient field is self-parallel up to the gradient of its norm:
`ℓ^i ∂_i ℓ^a = ½ η^{aa} ∂_a η(dφ, dφ)` (symmetry of second derivatives). -/
theorem ev_grad_transport (φ : Scalar d) (x : Vec d) (a : Fin d) :
    (∑ i, ev x (grad φ i) * ev x (D i (grad φ a))) = eta a / 2 * ev x (D a (normSq φ)) := by
  simp only [grad, normSq, map_sum, D_mul, D_const, zero_mul, zero_add, map_add, map_mul,
    ev_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_comm i a]
  ring

omit [NeZero d] in
/-- If `f` vanishes near `p`, so does each partial derivative. -/
theorem germ_D {f : Scalar d} {p : Vec d} (h : f.val =ᶠ[𝓝 p] 0) (i : Fin d) :
    (D i f).val =ᶠ[𝓝 p] 0 := by
  filter_upwards [h.eventually_nhds] with y hy
  exact partial_zero_of_germ hy i

/-- **THEOREM** (null rays of `η` are null rays of `e^{2x⁰} η`). If `η(dφ, dφ)` vanishes near
`p`, then `k = e^{−2x⁰} η^{-1} dφ` is null and affinely geodesic for `g = e^{2x⁰} η` near `p`. -/
theorem null_geodesic_of_null_function {φ : Scalar d} {p : Vec d}
    (hN : (normSq φ).val =ᶠ[𝓝 p] 0) :
    (tangentSquare (metric d) (rescale (grad φ))).val =ᶠ[𝓝 p] 0 ∧
      ∀ a, (acceleration (metric d) (rescale (grad φ)) a).val =ᶠ[𝓝 p] 0 := by
  refine ⟨?_, fun a => ?_⟩
  · filter_upwards [hN] with x hx
    change ev x _ = 0
    rw [ev_tangentSquare, ev_grad_sq]
    change _ * (normSq φ).val x = 0
    rw [hx]; simp
  · filter_upwards [hN, germ_D hN a] with x hx hdx
    change ev x _ = 0
    rw [ev_acceleration, ev_grad_transport, ev_grad_sq]
    change _ * (eta a / 2 * (D a (normSq φ)).val x + δ a 0 * (normSq φ).val x) = 0
    rw [hx, hdx]; simp

/-! ## The focusing spherical wave -/

/-- The coordinate `x^j` as a smooth scalar. -/
def coord (j : Fin d) : Scalar d :=
  ⟨fun x => x j, (show ContDiff ℝ ∞ (fun x : Vec d => x j) from
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff)⟩

omit [NeZero d] in
theorem ev_coord (j : Fin d) (x : Vec d) : ev x (coord j) = x j := rfl

omit [NeZero d] in
theorem D_coord (i j : Fin d) : D i (coord j) = C (δ j i) := by
  apply Subtype.ext; funext x
  change fderiv ℝ (fun y : Vec d => y j) x (Pi.single i 1) = δ j i
  have : (fun y : Vec d => y j) = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j :=
    rfl
  rw [this, ContinuousLinearMap.fderiv]
  simp [Pi.single_apply, δ]

/-- The spatial weight: `0` on `x⁰`, `1` on the other coordinates. -/
def spw (j : Fin d) : ℝ := if j = 0 then 0 else 1

theorem spw_sq (j : Fin d) : spw j * spw j = spw j := by unfold spw; split_ifs <;> simp

theorem spw_zero : spw (0 : Fin d) = 0 := by simp [spw]

/-- The squared spatial distance to `q`: `s = Σ_{j ≥ 1} (x^j − q^j)²`. -/
def sqDist (q : Vec d) : Scalar d :=
  ∑ j, C (spw j) * ((coord j - C (q j)) * (coord j - C (q j)))

theorem ev_sqDist (q x : Vec d) :
    ev x (sqDist q) = ∑ j, spw j * ((x j - q j) * (x j - q j)) := by
  simp [sqDist, map_sum, ev_coord]

theorem D_sqDist (q : Vec d) (i : Fin d) :
    D i (sqDist q) = C (2 * spw i) * (coord i - C (q i)) := by
  apply Subtype.ext; funext x
  change ev x (D i (sqDist q)) = ev x (C (2 * spw i) * (coord i - C (q i)))
  simp only [sqDist, map_sum, D_mul, D_const, map_sub, D_coord, zero_mul, zero_add, sub_zero,
    map_add, map_mul, ev_C, ev_coord]
  rw [Finset.sum_eq_single i]
  · simp [δ_self]; ring
  · intro b _ hb; simp [δ_ne hb]
  · simp

/-- A smooth positive function equal to `t` for `t ≥ 1/2`. -/
def hfun (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1) * t + (1 - Real.smoothTransition (4 * t - 1))

omit [NeZero d] in
theorem hfun_pos (t : ℝ) : 0 < hfun t := by
  unfold hfun
  have h0 := Real.smoothTransition.nonneg (4 * t - 1)
  have h1 := Real.smoothTransition.le_one (4 * t - 1)
  by_cases ht : t ≤ 1 / 4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · push Not at ht
    nlinarith

omit [NeZero d] in
theorem hfun_eq {t : ℝ} (ht : 1 / 2 ≤ t) : hfun t = t := by
  unfold hfun
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

omit [NeZero d] in
theorem hfun_contDiff : ContDiff ℝ ∞ hfun := by
  have hτ : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (4 * t - 1)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)
  exact (hτ.mul contDiff_id).add (contDiff_const.sub hτ)

/-- The smoothed spatial distance `r̃ = √(h(s))`: smooth on all of `ℝᵈ`, positive, and equal to
the spatial distance `|x − q|` wherever `|x − q|² ≥ 1/2`. -/
def rdist (q : Vec d) : Scalar d :=
  ⟨fun x => Real.sqrt (hfun ((sqDist q).val x)),
    (show ContDiff ℝ ∞ (fun x => Real.sqrt (hfun ((sqDist q).val x))) from
      (hfun_contDiff.comp (sqDist q).property).sqrt fun _ => (hfun_pos _).ne')⟩

theorem ev_rdist (q x : Vec d) : ev x (rdist q) = Real.sqrt (hfun (ev x (sqDist q))) := rfl

theorem rdist_pos (q x : Vec d) : 0 < ev x (rdist q) := Real.sqrt_pos.2 (hfun_pos _)

theorem sqDist_nonneg (q x : Vec d) : 0 ≤ ev x (sqDist q) := by
  rw [ev_sqDist]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by unfold spw; split_ifs <;> norm_num)
    (mul_self_nonneg _)

/-- **THEOREM**. Near a point at spatial distance `1` from `q`, `r̃² = s`. -/
theorem rdist_sq_germ {q p : Vec d} (hp : ev p (sqDist q) = 1) :
    (rdist q * rdist q - sqDist q).val =ᶠ[𝓝 p] 0 := by
  have hc : Continuous (sqDist q).val :=
    (show ContDiff ℝ ∞ (sqDist q).val from (sqDist q).property).continuous
  have h12 : (1 / 2 : ℝ) < (sqDist q).val p := by
    change (1 / 2 : ℝ) < ev p (sqDist q)
    rw [hp]; norm_num
  have hev : ∀ᶠ x in 𝓝 p, 1 / 2 < (sqDist q).val x :=
    hc.continuousAt.eventually (lt_mem_nhds h12)
  filter_upwards [hev] with x hx
  change 1 / 2 < ev x (sqDist q) at hx
  change ev x (rdist q) * ev x (rdist q) - ev x (sqDist q) = 0
  rw [ev_rdist, hfun_eq hx.le, Real.mul_self_sqrt (sqDist_nonneg q x)]
  ring

theorem rdist_at {q p : Vec d} (hp : ev p (sqDist q) = 1) : ev p (rdist q) = 1 := by
  rw [ev_rdist, hp, hfun_eq (by norm_num), Real.sqrt_one]

theorem spw_eq (i : Fin d) : spw i = eta i + δ i 0 := by
  unfold spw eta δ
  by_cases h : i = 0
  · subst h; simp
  · have : (i : ℕ) ≠ 0 := fun h' => h (Fin.ext (by simpa using h'))
    simp [h, this]

/-- The null function `φ = −λ (x⁰ + r̃)`: its level sets are spherical wavefronts converging on
the spatial point `q`. -/
def wave (lam : ℝ) (q : Vec d) : Scalar d := C (-lam) * (coord 0 + rdist q)

theorem D_wave (lam : ℝ) (q : Vec d) (a : Fin d) :
    D a (wave lam q) = C (-lam) * (C (δ 0 a) + D a (rdist q)) := by
  simp [wave, D_mul, D_coord, map_add]

theorem DD_wave (lam : ℝ) (q : Vec d) (i a : Fin d) :
    D i (D a (wave lam q)) = C (-lam) * D i (D a (rdist q)) := by
  simp [D_wave, D_mul, map_add]

/-- **THEOREM** (first derivatives of `r̃` near `p`): `r̃ ∂_i r̃ = (x^i − q^i)` spatially, `0`
along `x⁰`. -/
theorem rdist_first {q p : Vec d} (hp : ev p (sqDist q) = 1) :
    ∀ᶠ x in 𝓝 p, ∀ i, ev x (rdist q) * ev x (D i (rdist q)) = spw i * (x i - q i) := by
  refine Filter.eventually_all.2 fun i => ?_
  filter_upwards [germ_D (rdist_sq_germ hp) i] with x hx
  change ev x (D i (rdist q * rdist q - sqDist q)) = 0 at hx
  simp only [map_sub, D_mul, D_sqDist, map_add, map_mul, ev_C, ev_coord] at hx
  linarith

/-- **THEOREM** (second derivatives of `r̃` at `p`):
`∂_j ∂_i r̃ (p) = spw_i δ_{ij} − ∂_i r̃(p) ∂_j r̃(p)`. -/
theorem rdist_second {q p : Vec d} (hp : ev p (sqDist q) = 1) (i j : Fin d) :
    ev p (D j (D i (rdist q))) = spw i * δ i j - ev p (D i (rdist q)) * ev p (D j (rdist q)) := by
  have h := partial_zero_of_germ (germ_D (rdist_sq_germ hp) i) j
  simp only [map_sub, D_mul, D_sqDist, D_coord, D_const, map_add, map_mul, ev_C,
    rdist_at hp, sub_zero, zero_mul, map_zero] at h
  linarith

/-- **THEOREM**. The wave is null near `p`: `η(dφ, dφ) = 0` on a neighbourhood. -/
theorem wave_null {q p : Vec d} (hp : ev p (sqDist q) = 1) (lam : ℝ) :
    (normSq (wave lam q)).val =ᶠ[𝓝 p] 0 := by
  filter_upwards [rdist_first hp, rdist_sq_germ hp] with x hx hsq
  change ev x (rdist q * rdist q - sqDist q) = 0 at hsq
  rw [map_sub, map_mul, ev_sqDist] at hsq
  change ev x (normSq (wave lam q)) = 0
  set r := ev x (rdist q)
  set y : Fin d → ℝ := fun i => ev x (D i (rdist q))
  have hr : 0 < r := rdist_pos q x
  have hy0 : y 0 = 0 := by
    have := hx 0
    rw [spw_zero, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  have hsum : ∑ a, spw a * (y a * y a) = 1 := by
    have h2 : r * r * ∑ a, spw a * (y a * y a) = r * r := by
      rw [Finset.mul_sum]
      calc ∑ a, r * r * (spw a * (y a * y a)) = ∑ a, spw a * ((x a - q a) * (x a - q a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have := hx a
            have hs := spw_sq a
            change r * y a = _ at this
            calc r * r * (spw a * (y a * y a)) = spw a * ((r * y a) * (r * y a)) := by ring
              _ = spw a * ((spw a * (x a - q a)) * (spw a * (x a - q a))) := by rw [this]
              _ = (spw a * spw a) * spw a * ((x a - q a) * (x a - q a)) := by ring
              _ = _ := by rw [hs, hs]
        _ = r * r := by linarith
    have hrr : r * r ≠ 0 := by positivity
    have := mul_left_cancel₀ hrr (h2.trans (mul_one (r * r)).symm)
    exact this
  simp only [normSq, D_wave, map_sum, map_mul, map_add, ev_C]
  have term : ∀ a, eta a * (-lam * (δ 0 a + y a)) * (-lam * (δ 0 a + y a)) =
      lam * lam * (spw a * (y a * y a) - δ a 0) := by
    intro a
    by_cases ha : a = 0
    · subst ha; rw [hy0]; simp [eta_of_zero, spw_zero]
    · simp [eta_of_ne ha, δ_ne (Ne.symm ha), δ_ne ha, spw, ha]; ring
  rw [Finset.sum_congr rfl fun a _ => term a, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp
  · intro b _ hb; simp [δ_ne hb]
  · simp

/-! ## The congruence through every point and every null direction -/

omit [NeZero d] in
theorem minkowskiForm_eta (x y : Vec d) : minkowskiForm x y = ∑ i, eta i * x i * y i := by
  unfold minkowskiForm minkowskiMatrix
  simp only [dotProduct, Matrix.mulVec_diagonal, eta]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem null_time_ne_zero {u : Vec d} (hu : IsNull u) : u 0 ≠ 0 := by
  intro h0
  apply hu.2
  have hf := hu.1
  rw [minkowskiForm_eq, h0] at hf
  simp only [mul_zero, neg_zero, zero_add] at hf
  have hsq : ∀ i ∈ Finset.univ.erase (0 : Fin d), u i * u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).1 hf
  funext i
  by_cases hi : i = 0
  · subst hi; exact h0
  · exact mul_self_eq_zero.1 (hsq i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩))

theorem eta_mul_spw (a : Fin d) : eta a * spw a = spw a := by
  by_cases ha : a = 0
  · subst ha; simp [spw_zero]
  · simp [eta_of_ne ha, spw, ha]

theorem sum_spw_mul (f : Fin d → ℝ) : ∑ i, spw i * f i = (∑ i, eta i * f i) + f 0 := by
  simp only [spw_eq, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp
  · intro b _ hb; simp [δ_ne hb]
  · simp

/-- The amplitude `λ = e^{p⁰} û⁰` of the wave for the null direction `û` at `p`. -/
def lamOf (p u : Vec d) : ℝ := Real.exp (p 0) * u 0

/-- The focus `q = p + û/û⁰` (spatial part used): unit spatial distance from `p`, in the
direction the ray of `û` travels. -/
def focus (p u : Vec d) : Vec d := fun j => p j + u j / u 0

/-- **The congruence** for `û` at `p`: `k = e^{−2x⁰} η^{-1} dφ`, `φ = −λ (x⁰ + r̃)`, the light rays
converging on `focus p û`. -/
def cong (p u : Vec d) : Velocity d := rescale (grad (wave (lamOf p u) (focus p u)))

theorem sqDist_focus {p u : Vec d} (hu : IsNull u) : ev p (sqDist (focus p u)) = 1 := by
  have h0 := null_time_ne_zero hu
  rw [ev_sqDist]
  have : ∀ j, spw j * ((p j - focus p u j) * (p j - focus p u j)) =
      spw j * (u j * u j) / (u 0 * u 0) := by
    intro j; unfold focus; field_simp; ring
  rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_div, sum_spw_mul]
  have hn : (∑ i, eta i * (u i * u i)) = 0 := by
    rw [← hu.1, minkowskiForm_eta]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hn, zero_add, div_self (mul_ne_zero h0 h0)]

/-- `∂_i r̃ (p) = −spw_i û^i / û⁰`. -/
theorem drdist_at {p u : Vec d} (hu : IsNull u) (i : Fin d) :
    ev p (D i (rdist (focus p u))) = -(spw i * u i / u 0) := by
  have h := (rdist_first (sqDist_focus (p := p) hu)).self_of_nhds i
  rw [rdist_at (sqDist_focus (p := p) hu), one_mul] at h
  rw [h]; unfold focus; ring

/-- `ℓ(p) = e^{p⁰} û`. -/
theorem ell_at {p u : Vec d} (hu : IsNull u) (a : Fin d) :
    ev p (grad (wave (lamOf p u) (focus p u)) a) = Real.exp (p 0) * u a := by
  have h0 := null_time_ne_zero hu
  simp only [grad, D_wave, map_mul, map_add, ev_C, drdist_at hu, lamOf]
  by_cases ha : a = 0
  · subst ha; simp [eta_of_zero, spw_zero, δ]
  · simp [eta_of_ne ha, spw, ha, δ_ne (Ne.symm ha)]; field_simp

/-- **THEOREM**. The tangent at `p` is `e^{−p⁰} û`, the coordinate components of the frame vector
`û`. -/
theorem cong_tangent {p u : Vec d} (hu : IsNull u) :
    value p (cong p u) = Real.exp (-p 0) • u := by
  funext a
  simp only [value, cong, rescale, map_mul, ev_expS, ell_at hu, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

/-- **THEOREM**. The velocity gradient at `p`, in closed form. -/
theorem cong_deformation {p u : Vec d} (hu : IsNull u) (a i : Fin d) :
    ev p (deformation (metric d) (cong p u) a i) = Real.exp (-p 0) *
      (-(spw a * (u 0 * δ a i - spw i * u a * u i / u 0)) - δ i 0 * u a + δ a i * u 0 +
        δ a 0 * eta i * u i) := by
  have h0 := null_time_ne_zero hu
  have hp := sqDist_focus (p := p) hu
  have hD : ev p (D i (grad (wave (lamOf p u) (focus p u)) a)) =
      -(Real.exp (p 0) * (spw a * (u 0 * δ a i - spw i * u a * u i / u 0))) := by
    simp only [grad, D_mul, D_const, zero_mul, zero_add, DD_wave, map_mul, ev_C,
      rdist_second hp a i, drdist_at hu, lamOf]
    have hs := eta_mul_spw a
    field_simp
    linear_combination (-(u 0 ^ 2 * δ a i) + u a * spw i * u i) * hs
  rw [cong, ev_deformation, hD, ell_at hu, ell_at hu, ell_at hu]
  have he : Real.exp (-2 * p 0) * Real.exp (p 0) = Real.exp (-p 0) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (-(spw a * (u 0 * δ a i - spw i * u a * u i / u 0)) - δ i 0 * u a +
    δ a i * u 0 + δ a 0 * eta i * u i) * he

theorem atPoint_g (p : Vec d) : atPoint p (metric d).g = Real.exp (2 * p 0) • minkowskiMatrix d := by
  ext a b
  change ev p (expS 2 * C (minkowskiMatrix d a b)) = _
  rw [map_mul, ev_expS, ev_C, Matrix.smul_apply, smul_eq_mul]

/-- **THEOREM**. `g(p)(e^{−p⁰} û, v) = e^{p⁰} η(û, v)`. -/
theorem metricForm_scaled (p u v : Vec d) :
    metricForm (metric d) p (Real.exp (-p 0) • u) v = Real.exp (p 0) * minkowskiForm u v := by
  unfold metricForm minkowskiForm
  rw [atPoint_g, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- **THEOREM** (zero expansion, shear and twist at `p`). The optical map annihilates every `v`
with `η(û, v) = 0`. -/
theorem cong_screen {p u : Vec d} (hu : IsNull u) (v : Vec d) (hv : minkowskiForm u v = 0) :
    atPoint p (deformation (metric d) (cong p u)) *ᵥ v = 0 := by
  have h0 := null_time_ne_zero hu
  have hv' : (∑ i, eta i * u i * v i) = 0 := by rw [← minkowskiForm_eta]; exact hv
  have hspw : (∑ i, spw i * u i * v i) = u 0 * v 0 := by
    have := sum_spw_mul (fun i => u i * v i)
    rw [Finset.sum_congr rfl fun i _ => mul_assoc (spw i) (u i) (v i), this,
      Finset.sum_congr rfl fun i _ => (mul_assoc (eta i) (u i) (v i)).symm, hv', zero_add]
  funext a
  simp only [Matrix.mulVec, dotProduct, atPoint, cong_deformation hu, Pi.zero_apply]
  have expand : ∀ i, Real.exp (-p 0) *
      (-(spw a * (u 0 * δ a i - spw i * u a * u i / u 0)) - δ i 0 * u a + δ a i * u 0 +
        δ a 0 * eta i * u i) * v i =
      Real.exp (-p 0) * (-(spw a * u 0) * (v i * δ a i) + spw a * u a / u 0 * (spw i * u i * v i) -
        u a * (v i * δ i 0) + u 0 * (v i * δ a i) + δ a 0 * (eta i * u i * v i)) := by
    intro i; ring
  rw [Finset.sum_congr rfl fun i _ => expand i, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_mul_δ_left (fun i => v i), sum_mul_δ_right (fun i => v i), hspw, hv']
  have hcase : (1 - spw a) * (u 0 * v a - u a * v 0) = 0 := by
    by_cases ha : a = 0
    · subst ha; ring
    · simp [spw, ha]
  field_simp
  linear_combination Real.exp (-p 0) * hcase

/-- The orthonormal frame `ê_a = e^{−p⁰} ∂_a` at `p`. -/
def frame (p : Vec d) : PointFrame (metric d) p where
  E := Real.exp (-p 0) • (1 : Matrix (Fin d) (Fin d) ℝ)
  orthonormal := by
    rw [atPoint_g, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp

theorem frame_mulVec (p u : Vec d) : (frame p).E *ᵥ u = Real.exp (-p 0) • u := by
  simp [frame, Matrix.smul_mulVec]

/-- **THEOREM**. The frame Ricci tensor of `frame p` is `R̂(p)` of `ConformalFRW`. -/
theorem frame_ricci (p : Vec d) : (frame p).ricci = Rhat p := by
  ext a b
  simp only [PointFrame.ricci, frame, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
  change Real.exp (-p 0) * (Real.exp (-p 0) * ev p (ricci (metric d) a b)) =
    ev p (expS (-2) * ricci (metric d) a b)
  rw [map_mul, ev_expS, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- **CONSTRUCTION** (the equilibrium congruences of `e^{2x⁰} η`). At every point `p` and for every
null frame direction `û`, the converging spherical wave `cong p û` is an equilibrium null
congruence of the metric with tangent `e^{−p⁰} û`: null and affinely geodesic near `p`
(`null_geodesic_of_null_function`, `wave_null`), with vanishing optical map on the screen
(`cong_screen`). -/
def congruence (p : Vec d) : EquilibriumCongruences (metric d) p (frame p) := fun u hu =>
  { k := cong p u
    tangent := by rw [cong_tangent hu, frame_mulVec]
    nonzero := by
      rw [frame_mulVec]
      exact smul_ne_zero (Real.exp_pos _).ne' hu.2
    null_near := (null_geodesic_of_null_function (wave_null (sqDist_focus (p := p) hu) _)).1
    geodesic := (null_geodesic_of_null_function (wave_null (sqDist_focus (p := p) hu) _)).2
    screen_zero := fun v hv => by
      refine ⟨0, ?_⟩
      rw [zero_smul]
      rw [frame_mulVec, metricForm_scaled] at hv
      exact cong_screen hu v ((mul_eq_zero.1 hv).resolve_left (Real.exp_pos _).ne') }

/-- **THEOREM** (`deltaA_from_congruence` for `e^{2x⁰} η`). At every point `p` and every null
`û`, the area change read from the light rays of the metric, `−c dθ/dλ (p)` along `cong p û`, is
`c û·R̂(p) û`. -/
theorem deltaA_from_congruence (p : Vec d) (c : ℝ) (u : Vec d) (hu : IsNull u) :
    congruenceDeltaA (congruence p) c u = c * (u ⬝ᵥ (Rhat p *ᵥ u)) := by
  rw [Geometry.deltaA_from_congruence _ _ _ hu, frame_ricci]

/-- **THEOREM**. The same, unfolded: `−c · dθ/dλ (p) = c û·R̂(p) û` for the explicit wave. -/
theorem focusing_eq (p : Vec d) (c : ℝ) (u : Vec d) (hu : IsNull u) :
    -c * ev p (along (cong p u) (expansion (metric d) (cong p u))) = c * (u ⬝ᵥ (Rhat p *ᵥ u)) := by
  have h := deltaA_from_congruence p c u hu
  simpa [congruenceDeltaA, hu, congruence] using h

/-- **THEOREM**. The expansion vanishes at `p`: the pencil is in equilibrium there. -/
theorem expansion_at (p : Vec d) (u : Vec d) (hu : IsNull u) :
    ev p (expansion (metric d) (cong p u)) = 0 :=
  expansion_zero_chart (congruence p u hu)

end

end Unification.Geometry.ConformalCongruence

#print axioms Unification.Geometry.ConformalCongruence.rescale
#print axioms Unification.Geometry.ConformalCongruence.sum_γr_mul
#print axioms Unification.Geometry.ConformalCongruence.ev_deformation
#print axioms Unification.Geometry.ConformalCongruence.sum_mul_δ_left
#print axioms Unification.Geometry.ConformalCongruence.sum_mul_δ_right
#print axioms Unification.Geometry.ConformalCongruence.ev_acceleration
#print axioms Unification.Geometry.ConformalCongruence.ev_tangentSquare
#print axioms Unification.Geometry.ConformalCongruence.grad
#print axioms Unification.Geometry.ConformalCongruence.normSq
#print axioms Unification.Geometry.ConformalCongruence.not_normalAt
#print axioms Unification.Geometry.ConformalCongruence.ev_grad_sq
#print axioms Unification.Geometry.ConformalCongruence.ev_grad_transport
#print axioms Unification.Geometry.ConformalCongruence.germ_D
#print axioms Unification.Geometry.ConformalCongruence.null_geodesic_of_null_function
#print axioms Unification.Geometry.ConformalCongruence.coord
#print axioms Unification.Geometry.ConformalCongruence.ev_coord
#print axioms Unification.Geometry.ConformalCongruence.D_coord
#print axioms Unification.Geometry.ConformalCongruence.spw
#print axioms Unification.Geometry.ConformalCongruence.spw_sq
#print axioms Unification.Geometry.ConformalCongruence.spw_zero
#print axioms Unification.Geometry.ConformalCongruence.sqDist
#print axioms Unification.Geometry.ConformalCongruence.ev_sqDist
#print axioms Unification.Geometry.ConformalCongruence.D_sqDist
#print axioms Unification.Geometry.ConformalCongruence.hfun
#print axioms Unification.Geometry.ConformalCongruence.hfun_pos
#print axioms Unification.Geometry.ConformalCongruence.hfun_eq
#print axioms Unification.Geometry.ConformalCongruence.hfun_contDiff
#print axioms Unification.Geometry.ConformalCongruence.rdist
#print axioms Unification.Geometry.ConformalCongruence.ev_rdist
#print axioms Unification.Geometry.ConformalCongruence.rdist_pos
#print axioms Unification.Geometry.ConformalCongruence.sqDist_nonneg
#print axioms Unification.Geometry.ConformalCongruence.rdist_sq_germ
#print axioms Unification.Geometry.ConformalCongruence.rdist_at
#print axioms Unification.Geometry.ConformalCongruence.spw_eq
#print axioms Unification.Geometry.ConformalCongruence.wave
#print axioms Unification.Geometry.ConformalCongruence.D_wave
#print axioms Unification.Geometry.ConformalCongruence.DD_wave
#print axioms Unification.Geometry.ConformalCongruence.rdist_first
#print axioms Unification.Geometry.ConformalCongruence.rdist_second
#print axioms Unification.Geometry.ConformalCongruence.wave_null
#print axioms Unification.Geometry.ConformalCongruence.minkowskiForm_eta
#print axioms Unification.Geometry.ConformalCongruence.null_time_ne_zero
#print axioms Unification.Geometry.ConformalCongruence.eta_mul_spw
#print axioms Unification.Geometry.ConformalCongruence.sum_spw_mul
#print axioms Unification.Geometry.ConformalCongruence.lamOf
#print axioms Unification.Geometry.ConformalCongruence.focus
#print axioms Unification.Geometry.ConformalCongruence.cong
#print axioms Unification.Geometry.ConformalCongruence.sqDist_focus
#print axioms Unification.Geometry.ConformalCongruence.drdist_at
#print axioms Unification.Geometry.ConformalCongruence.ell_at
#print axioms Unification.Geometry.ConformalCongruence.cong_tangent
#print axioms Unification.Geometry.ConformalCongruence.cong_deformation
#print axioms Unification.Geometry.ConformalCongruence.atPoint_g
#print axioms Unification.Geometry.ConformalCongruence.metricForm_scaled
#print axioms Unification.Geometry.ConformalCongruence.cong_screen
#print axioms Unification.Geometry.ConformalCongruence.frame
#print axioms Unification.Geometry.ConformalCongruence.frame_mulVec
#print axioms Unification.Geometry.ConformalCongruence.frame_ricci
#print axioms Unification.Geometry.ConformalCongruence.congruence
#print axioms Unification.Geometry.ConformalCongruence.deltaA_from_congruence
#print axioms Unification.Geometry.ConformalCongruence.focusing_eq
#print axioms Unification.Geometry.ConformalCongruence.expansion_at
