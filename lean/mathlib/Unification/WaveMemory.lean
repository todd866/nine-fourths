import Unification.Geometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Plane gravitational waves and gravitational-wave memory as a passage record

**Proof.**
1. In Brinkmann coordinates `(u, v, x, y)` on `ℝ⁴`, the metric
   `g = 2 du dv + dx² + dy² - H du²` is nondegenerate everywhere with determinant `-1`
   and polynomial inverse (`brinkmannMetric`, `brinkmannMetric_inv`). When `H` is
   independent of `v` (`D 1 H = 0`), all Ricci components vanish except
   `Ric_{00} = ½ (H_{xx} + H_{yy})` (`brinkmann_ricci`). For the quadrupole profile
   `H = ½ k(u)(x² - y²)`, `H_{xx} + H_{yy} = k(u) - k(u) = 0`, so `pp_wave_vacuum` proves
   exact Ricci-flatness (`ricci = 0`) while transverse Riemann components equal
   `± ½ k(u)` (`pp_wave_riemann_x`, `pp_wave_riemann_y`).
2. Along `u`-parameterized geodesics of `ppWaveMetric`, the transverse coordinates satisfy
   `x'' = -½ k(u) x` and `y'' = +½ k(u) y` (`pp_wave_transverse_deviation`), matching the
   1D transverse geodesic-deviation interface `ξ'' = ± k(u) ξ` (`TransverseDeviation`,
   rescaled by `2` when `g_{uu} = -H` vs. `g_{uu} = -2H`).
3. From `TransverseDeviation` on a pulse `WavePulse` supported on `[0, u₁]`:
   - `memory_written_only_during_passage`: `ξ'` is constant on every convex region where
     `k = 0`, in particular for all `u ≤ 0` before arrival and all `u ≥ u₁` after departure.
   - `memory_permanent`: for initially comoving particles (`ξ'(0) = 0`), a nonnegative
     nonzero pulse keeping `ξ > 0` on `[0, u₁]` leaves a permanent nonzero constant
     velocity `ξ'(u) = ξ'(u₁) ≠ 0` and linear separation `ξ(u) = ξ(u₁) + ξ'(u₁)(u - u₁)`
     for all `u ≥ u₁` (velocity memory); on the stretching polarization `+k(u) ξ`,
     `stretching_stays_positive` and `memory_permanent_plus` discharge `ξ > 0`
     unconditionally from `ξ(0) > 0`. `displacement_memory` characterizes the `ξ' = 0`
     post-pulse special case by vanishing net pulse integral `∫₀^{u₁} k ξ = 0`, giving a
     permanent static shift `ξ(u) - ξ(0) = ∓ ∫₀^{u₁} u k(u) ξ(u) du`.
   - `memory_is_a_record`: the late-time velocity `ξ'(u)` (`u ≥ u₁`) determines the pulse
     integral `∫₀^{u₁} k ξ`, two pulses with equal integrals leave identical post-pulse
     velocities, and `distinct_pulses_same_record` exhibits two distinct positive pulses
     `k₁ ≠ k₂` on `[0, 1]` leaving the exact same post-passage velocity record from
     identical initial data, proving that the record holds a reduction of the wave rather
     than the wave itself.

**Physics input.** Brinkmann (1925) coordinates for plane-fronted waves; Bondi, Pirani
and Robinson (1959) sandwich waves and test-particle velocity/displacement memory;
Christodoulou (1991, *Phys. Rev. Lett.* 67, 1486) permanent nonlinear gravitational-wave
memory in general relativity. The 1D transverse deviation equation `ξ'' = ± k(u) ξ` is
packaged as a named structure field in `TransverseDeviation` and also connected directly
to coordinate geodesics of `ppWaveMetric`.

**Reading.** Gravitational-wave memory itself is standard general relativity. Within the
registration reading, curvature updates the test-particle record only while the wave
passes (`k(u) ≠ 0`), and the retained observable after passage is a low-dimensional
integral reduction of the history rather than the full wave profile.
-/

namespace Unification.WaveMemory

open Matrix MeasureTheory Set Filter Unification.Geometry
open scoped ContDiff Topology BigOperators

noncomputable section

/-! ## 1. Brinkmann plane-wave metric and `pp_wave_vacuum` -/

/-- Coordinate projection `p ↦ p i` as a smooth scalar field on `ℝ⁴`. -/
def coord (i : Fin 4) : Scalar 4 :=
  ⟨fun p => p i,
    (contDiff_apply ℝ (fun _ => ℝ) i : ContDiff ℝ ∞ fun p : Vec 4 => p i)⟩

/-- Coordinate partial derivative of a coordinate function. -/
@[simp] theorem D_coord (j i : Fin 4) :
    D j (coord i) = if i = j then 1 else 0 := by
  apply Subtype.ext
  funext p
  let proj : Vec 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hf : HasFDerivAt (fun x : Vec 4 => x i) proj p := proj.hasFDerivAt
  change fderiv ℝ (fun x : Vec 4 => x i) p (Pi.single j (1 : ℝ)) =
    (if i = j then (1 : Scalar 4) else 0).val p
  rw [hf.fderiv]
  change (Pi.single j (1 : ℝ) : Vec 4) i = _
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Lift a smooth 1D profile `k(u)` along the retarded-time coordinate `u = p 0`. -/
def liftU (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) : Scalar 4 :=
  ⟨fun p => k (p 0),
    (hk.comp (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 4)) :
      ContDiff ℝ ∞ fun p : Vec 4 => k (p 0))⟩

@[simp] theorem ev_liftU (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (p : Vec 4) :
    ev p (liftU k hk) = k (p 0) := rfl

/-- A profile depending only on `u = p 0` has zero partial derivative along `v, x, y`. -/
theorem D_liftU_of_ne_zero (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) {j : Fin 4} (hj : j ≠ 0) :
    D j (liftU k hk) = 0 := by
  apply Subtype.ext
  funext p
  let proj0 : Vec 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hk_diff : DifferentiableAt ℝ k (proj0 p) := hk.differentiable (by simp) (proj0 p)
  have hcomp := hk_diff.hasFDerivAt.comp p proj0.hasFDerivAt
  change fderiv ℝ (k ∘ ⇑proj0) p (Pi.single j (1 : ℝ)) = 0
  rw [hcomp.fderiv]
  simp [proj0, Pi.single_eq_of_ne hj.symm]

/-- Pointwise matrix of Brinkmann metric components `g = 2 du dv + dx² + dy² - h du²`
in coordinates `(0, 1, 2, 3) = (u, v, x, y)`. -/
def brinkmannMatrix (h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b =>
    if a = 0 ∧ b = 0 then -h
    else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1
    else if (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then 1
    else 0

/-- Pointwise inverse matrix of `brinkmannMatrix h`. -/
def brinkmannInvMatrix (h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b =>
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1
    else if a = 1 ∧ b = 1 then h
    else if (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then 1
    else 0

theorem brinkmannMatrix_mul_inv (h : ℝ) :
    brinkmannMatrix h * brinkmannInvMatrix h = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, brinkmannMatrix, brinkmannInvMatrix]

theorem brinkmannInv_mul_matrix (h : ℝ) :
    brinkmannInvMatrix h * brinkmannMatrix h = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, brinkmannMatrix, brinkmannInvMatrix]

theorem brinkmannMatrix_isSymm (h : ℝ) : (brinkmannMatrix h).IsSymm := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

theorem brinkmannMatrix_det_ne_zero (h : ℝ) : (brinkmannMatrix h).det ≠ 0 := by
  have hdet := congrArg Matrix.det (brinkmannMatrix_mul_inv h)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

private theorem brinkmannMatrix_smooth (H : Scalar 4) (a b : Fin 4) :
    ContDiff ℝ ∞ (fun p => brinkmannMatrix (H.val p) a b) := by
  have hH : ContDiff ℝ ∞ H.val := H.property
  fin_cases a <;> fin_cases b <;>
    simp [brinkmannMatrix, contDiff_const, hH.neg]

/-- Brinkmann plane-fronted metric `g = 2 du dv + dx² + dy² - H du²` constructed via
`Geometry.Metric.ofComponents`. -/
def brinkmannMetric (H : Scalar 4) : Metric 4 :=
  Metric.ofComponents (fun p => brinkmannMatrix (H.val p))
    (brinkmannMatrix_smooth H)
    (fun p => brinkmannMatrix_isSymm (H.val p))
    (fun p => brinkmannMatrix_det_ne_zero (H.val p))

/-- Explicit smooth covariant tensor of `brinkmannMetric H`. -/
def brinkmannGTensor (H : Scalar 4) : Tensor 4 :=
  fun a b =>
    if a = 0 ∧ b = 0 then -H
    else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1
    else if (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then 1
    else 0

/-- Explicit smooth inverse tensor of `brinkmannMetric H`. -/
def brinkmannInvTensor (H : Scalar 4) : Tensor 4 :=
  fun a b =>
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1
    else if a = 1 ∧ b = 1 then H
    else if (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then 1
    else 0

theorem brinkmannMetric_g (H : Scalar 4) :
    (brinkmannMetric H).g = brinkmannGTensor H := by
  apply Matrix.ext
  intro a b
  apply Subtype.ext
  funext p
  fin_cases a <;> fin_cases b <;> rfl

theorem brinkmannMetric_inv (H : Scalar 4) :
    (brinkmannMetric H).inv = brinkmannInvTensor H := by
  have hleft : brinkmannInvTensor H * (brinkmannMetric H).g = 1 := by
    rw [brinkmannMetric_g]
    apply Matrix.ext
    intro a b
    apply Subtype.ext
    funext p
    change ev p ((brinkmannInvTensor H * brinkmannGTensor H) a b) = ev p ((1 : Tensor 4) a b)
    rw [Matrix.mul_apply, map_sum]
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_four, brinkmannInvTensor, brinkmannGTensor, ev]
  calc
    (brinkmannMetric H).inv = 1 * (brinkmannMetric H).inv := (Matrix.one_mul _).symm
    _ = (brinkmannInvTensor H * (brinkmannMetric H).g) * (brinkmannMetric H).inv := by rw [hleft]
    _ = brinkmannInvTensor H * ((brinkmannMetric H).g * (brinkmannMetric H).inv) :=
        Matrix.mul_assoc _ _ _
    _ = brinkmannInvTensor H := by rw [(brinkmannMetric H).inverse, Matrix.mul_one]

private theorem D_one_scalar (i : Fin 4) : D i (1 : Scalar 4) = 0 := D_const i 1

/-- When `H` is independent of `v` (`D 1 H = 0`), all `u`-components `Γ⁰_{bc}` vanish. -/
theorem brinkmann_gamma_zero (H : Scalar 4) (hv : D 1 H = 0) (b c : Fin 4) :
    gamma (brinkmannMetric H) 0 b c = 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [gamma, firstKind, brinkmannMetric_g, brinkmannMetric_inv,
      brinkmannGTensor, brinkmannInvTensor, D_one_scalar, hv]

/-- Exact `v`-components `Γ¹_{bc}` when `D 1 H = 0`. -/
theorem brinkmann_gamma_one (H : Scalar 4) (hv : D 1 H = 0) (b c : Fin 4) :
    gamma (brinkmannMetric H) 1 b c =
      if b = 0 ∧ c = 0 then -(C (1 / 2) * D 0 H)
      else if b = 0 ∧ (c = 2 ∨ c = 3) then -(C (1 / 2) * D c H)
      else if (b = 2 ∨ b = 3) ∧ c = 0 then -(C (1 / 2) * D b H)
      else 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [gamma, firstKind, Fin.sum_univ_four, brinkmannMetric_g, brinkmannMetric_inv,
      brinkmannGTensor, brinkmannInvTensor, D_one_scalar, hv]

/-- Exact `x`-components `Γ²_{bc}` of `brinkmannMetric H`. -/
theorem brinkmann_gamma_two (H : Scalar 4) (b c : Fin 4) :
    gamma (brinkmannMetric H) 2 b c =
      if b = 0 ∧ c = 0 then C (1 / 2) * D 2 H else 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [gamma, firstKind, brinkmannMetric_g, brinkmannMetric_inv,
      brinkmannGTensor, brinkmannInvTensor, D_one_scalar]

/-- Exact `y`-components `Γ³_{bc}` of `brinkmannMetric H`. -/
theorem brinkmann_gamma_three (H : Scalar 4) (b c : Fin 4) :
    gamma (brinkmannMetric H) 3 b c =
      if b = 0 ∧ c = 0 then C (1 / 2) * D 3 H else 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [gamma, firstKind, brinkmannMetric_g, brinkmannMetric_inv,
      brinkmannGTensor, brinkmannInvTensor, D_one_scalar]

private theorem brinkmann_D1_Dj (H : Scalar 4) (hv : D 1 H = 0) (j : Fin 4) :
    D 1 (D j H) = 0 := by
  rw [D_comm 1 j H, hv, map_zero]

/-- Exact Ricci tensor of a Brinkmann wave (`D 1 H = 0`): the sole potentially nonzero
component is `Ric_{00} = ½ (H_{xx} + H_{yy})`. -/
theorem brinkmann_ricci (H : Scalar 4) (hv : D 1 H = 0) (b t : Fin 4) :
    ricci (brinkmannMetric H) b t =
      if b = 0 ∧ t = 0 then C (1 / 2) * (D 2 (D 2 H) + D 3 (D 3 H)) else 0 := by
  change (∑ a : Fin 4, riemann (brinkmannMetric H) a b a t) = _
  rw [Fin.sum_univ_four]
  simp only [riemann, Fin.sum_univ_four,
    brinkmann_gamma_zero H hv, brinkmann_gamma_one H hv,
    brinkmann_gamma_two H, brinkmann_gamma_three H]
  fin_cases b <;> fin_cases t <;>
    (simp [D_mul, D_const, brinkmann_D1_Dj H hv]; try ring)

/-- Transverse `x`-tidal Riemann component `R²_{020} = ½ H_{xx}` for a Brinkmann wave. -/
theorem brinkmann_riemann_x (H : Scalar 4) (hv : D 1 H = 0) :
    riemann (brinkmannMetric H) 2 0 2 0 = C (1 / 2) * D 2 (D 2 H) := by
  simp [riemann, brinkmann_gamma_zero H hv, brinkmann_gamma_two H, D_mul, D_const]

/-- Transverse `y`-tidal Riemann component `R³_{030} = ½ H_{yy}` for a Brinkmann wave. -/
theorem brinkmann_riemann_y (H : Scalar 4) (hv : D 1 H = 0) :
    riemann (brinkmannMetric H) 3 0 3 0 = C (1 / 2) * D 3 (D 3 H) := by
  simp [riemann, brinkmann_gamma_zero H hv, brinkmann_gamma_three H, D_mul, D_const]

/-- Quadrupole wave potential `H(u, v, x, y) = ½ k(u)(x² - y²)` on `ℝ⁴`. -/
def quadrupolePotential (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) : Scalar 4 :=
  C (1 / 2) * liftU k hk * (coord 2 * coord 2 - coord 3 * coord 3)

/-- Exact Brinkmann plane-wave metric `g = 2 du dv + dx² + dy² - H du²` with
`H = ½ k(u)(x² - y²)`. -/
def ppWaveMetric (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) : Metric 4 :=
  brinkmannMetric (quadrupolePotential k hk)

theorem quadrupolePotential_D1 (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    D 1 (quadrupolePotential k hk) = 0 := by
  have h0 : (1 : Fin 4) ≠ 0 := by decide
  simp [quadrupolePotential, D_mul, D_const, D_liftU_of_ne_zero k hk h0, D_coord]

theorem quadrupolePotential_D2_D2 (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    D 2 (D 2 (quadrupolePotential k hk)) = liftU k hk := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  simp [quadrupolePotential, D_mul, D_const, D_liftU_of_ne_zero k hk h20, D_coord]
  apply Subtype.ext
  funext p
  change (2 : ℝ)⁻¹ * k (p 0) * (1 + 1) = k (p 0)
  ring

theorem quadrupolePotential_D3_D3 (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    D 3 (D 3 (quadrupolePotential k hk)) = -liftU k hk := by
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  simp [quadrupolePotential, D_mul, D_const, D_liftU_of_ne_zero k hk h30, D_coord]
  apply Subtype.ext
  funext p
  change (2 : ℝ)⁻¹ * k (p 0) * (-1 + -1) = -k (p 0)
  ring

/-- Transverse harmonicity `H_{xx} + H_{yy} = 0` for `H = ½ k(u)(x² - y²)`. -/
theorem quadrupolePotential_laplacian_zero (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    D 2 (D 2 (quadrupolePotential k hk)) + D 3 (D 3 (quadrupolePotential k hk)) = 0 := by
  rw [quadrupolePotential_D2_D2, quadrupolePotential_D3_D3, add_neg_cancel]

/-- **1. Vacuum Einstein equation (`pp_wave_vacuum`).** The Brinkmann plane wave with
`H = ½ k(u)(x² - y²)` is Ricci-flat everywhere because `H_{xx} + H_{yy} = 0`. -/
theorem pp_wave_vacuum (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    ricci (ppWaveMetric k hk) = 0 := by
  apply Matrix.ext
  intro b t
  change ricci (brinkmannMetric (quadrupolePotential k hk)) b t = 0
  rw [brinkmann_ricci _ (quadrupolePotential_D1 k hk), quadrupolePotential_laplacian_zero,
    mul_zero, ite_self]

/-- Nonvanishing `x`-tidal Riemann component `R²_{020} = ½ k(u)` on `ppWaveMetric`. -/
theorem pp_wave_riemann_x (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    riemann (ppWaveMetric k hk) 2 0 2 0 = C (1 / 2) * liftU k hk := by
  change riemann (brinkmannMetric (quadrupolePotential k hk)) 2 0 2 0 = _
  rw [brinkmann_riemann_x _ (quadrupolePotential_D1 k hk), quadrupolePotential_D2_D2]

/-- Nonvanishing `y`-tidal Riemann component `R³_{030} = -½ k(u)` on `ppWaveMetric`. -/
theorem pp_wave_riemann_y (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    riemann (ppWaveMetric k hk) 3 0 3 0 = -(C (1 / 2) * liftU k hk) := by
  change riemann (brinkmannMetric (quadrupolePotential k hk)) 3 0 3 0 = _
  rw [brinkmann_riemann_y _ (quadrupolePotential_D1 k hk), quadrupolePotential_D3_D3, mul_neg]

/-! ## 2. Transverse geodesic deviation and passage-only permanent memory -/

/-- Covariant worldline acceleration `γ''^a + Γ^a_{bc}(γ(u)) γ'^b γ'^c` in `Metric d`. -/
def curveAcceleration {d : ℕ} (m : Metric d)
    (γ γ' γ'' : ℝ → Vec d) (u : ℝ) (a : Fin d) : ℝ :=
  γ'' u a + ∑ b, ∑ c, ev (γ u) (gamma m a b c) * γ' u b * γ' u c

/-- Exact transverse coordinate-geodesic difference in `ppWaveMetric k`:
for any two `u`-affine geodesics (`γ'_i(u)^0 = 1`), their transverse separations
`ξ_x = x₂ - x₁` and `ξ_y = y₂ - y₁` satisfy `ξ_x'' = -½ k(u) ξ_x` and `ξ_y'' = +½ k(u) ξ_y`
(so rescaling `k ↦ 2k`, corresponding to `g_{uu} = -2H`, gives `ξ'' = ∓ k(u) ξ`). -/
theorem pp_wave_transverse_deviation (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (γ₁ γ₁' γ₁'' γ₂ γ₂' γ₂'' : ℝ → Vec 4)
    (hu₁ : ∀ u, γ₁' u 0 = 1) (hu₂ : ∀ u, γ₂' u 0 = 1)
    (hx₁ : ∀ u, HasDerivAt (fun s => γ₁' s 2) (γ₁'' u 2) u)
    (hx₂ : ∀ u, HasDerivAt (fun s => γ₂' s 2) (γ₂'' u 2) u)
    (hy₁ : ∀ u, HasDerivAt (fun s => γ₁' s 3) (γ₁'' u 3) u)
    (hy₂ : ∀ u, HasDerivAt (fun s => γ₂' s 3) (γ₂'' u 3) u)
    (hgeo₁_x : ∀ u, curveAcceleration (ppWaveMetric k hk) γ₁ γ₁' γ₁'' u 2 = 0)
    (hgeo₂_x : ∀ u, curveAcceleration (ppWaveMetric k hk) γ₂ γ₂' γ₂'' u 2 = 0)
    (hgeo₁_y : ∀ u, curveAcceleration (ppWaveMetric k hk) γ₁ γ₁' γ₁'' u 3 = 0)
    (hgeo₂_y : ∀ u, curveAcceleration (ppWaveMetric k hk) γ₂ γ₂' γ₂'' u 3 = 0) :
    (∀ u, HasDerivAt (fun s => γ₂' s 2 - γ₁' s 2)
      (-(1 / 2 : ℝ) * k (γ₂ u 0) * γ₂ u 2 - (-(1 / 2 : ℝ) * k (γ₁ u 0) * γ₁ u 2)) u) ∧
    (∀ u, HasDerivAt (fun s => γ₂' s 3 - γ₁' s 3)
      ((1 / 2 : ℝ) * k (γ₂ u 0) * γ₂ u 3 - (1 / 2 : ℝ) * k (γ₁ u 0) * γ₁ u 3) u) := by
  have hD2 (p : Vec 4) : (D 2 (quadrupolePotential k hk)).val p = k (p 0) * p 2 := by
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have hd : D 2 (quadrupolePotential k hk) =
        C (1 / 2) * liftU k hk * (coord 2 + coord 2) := by
      simp [quadrupolePotential, D_mul, D_const, D_liftU_of_ne_zero k hk h20, D_coord]
    rw [hd]
    change (1 / 2 : ℝ) * k (p 0) * (p 2 + p 2) = k (p 0) * p 2
    ring
  have hD3 (p : Vec 4) : (D 3 (quadrupolePotential k hk)).val p = -(k (p 0) * p 3) := by
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    have hd : D 3 (quadrupolePotential k hk) =
        C (1 / 2) * liftU k hk * -(coord 3 + coord 3) := by
      simp [quadrupolePotential, D_mul, D_const, D_liftU_of_ne_zero k hk h30, D_coord]
    rw [hd]
    change (1 / 2 : ℝ) * k (p 0) * -(p 3 + p 3) = -(k (p 0) * p 3)
    ring
  have hacc_x (γ γ' γ'' : ℝ → Vec 4) (hu : ∀ u, γ' u 0 = 1)
      (hg : ∀ u, curveAcceleration (ppWaveMetric k hk) γ γ' γ'' u 2 = 0) (u : ℝ) :
      γ'' u 2 = -(1 / 2 : ℝ) * k (γ u 0) * γ u 2 := by
    have h := hg u
    unfold curveAcceleration ppWaveMetric at h
    simp [Fin.sum_univ_four, brinkmann_gamma_two, hu u, ev, C] at h
    rw [hD2] at h
    linarith
  have hacc_y (γ γ' γ'' : ℝ → Vec 4) (hu : ∀ u, γ' u 0 = 1)
      (hg : ∀ u, curveAcceleration (ppWaveMetric k hk) γ γ' γ'' u 3 = 0) (u : ℝ) :
      γ'' u 3 = (1 / 2 : ℝ) * k (γ u 0) * γ u 3 := by
    have h := hg u
    unfold curveAcceleration ppWaveMetric at h
    simp [Fin.sum_univ_four, brinkmann_gamma_three, hu u, ev, C] at h
    rw [hD3] at h
    linarith
  refine ⟨fun u => ?_, fun u => ?_⟩
  · convert (hx₂ u).sub (hx₁ u) using 1
    rw [hacc_x γ₂ γ₂' γ₂'' hu₂ hgeo₂_x u, hacc_x γ₁ γ₁' γ₁'' hu₁ hgeo₁_x u]
  · convert (hy₂ u).sub (hy₁ u) using 1
    rw [hacc_y γ₂ γ₂' γ₂'' hu₂ hgeo₂_y u, hacc_y γ₁ γ₁' γ₁'' hu₁ hgeo₁_y u]

/-- Transverse polarization branch (`+1` or `-1`) in `ξ''(u) = ± k(u) ξ(u)`. -/
inductive Polarization : Type
  | plus : Polarization
  | minus : Polarization
  deriving DecidableEq, Repr

/-- Sign `±1` associated with a transverse polarization branch. -/
def Polarization.sign : Polarization → ℝ
  | .plus => 1
  | .minus => -1

@[simp] theorem Polarization.sign_sq (p : Polarization) : p.sign * p.sign = 1 := by
  cases p <;> norm_num [Polarization.sign]

theorem Polarization.sign_ne_zero (p : Polarization) : p.sign ≠ 0 := by
  cases p <;> norm_num [Polarization.sign]

/-- A sandwich gravitational-wave profile `k(u)` supported on `[0, u₁]`
(Bondi, Pirani & Robinson 1959). -/
structure WavePulse where
  /-- Tidal wave profile `k(u)`. -/
  k : ℝ → ℝ
  /-- Pulse end retarded time `u₁ ≥ 0`. -/
  u₁ : ℝ
  /-- Nonnegativity of `u₁`. -/
  u₁_nonneg : 0 ≤ u₁
  /-- Continuity of `k` on `ℝ`. -/
  continuous_k : Continuous k
  /-- Support of `k` lies inside `[0, u₁]`. -/
  support_subset : Function.support k ⊆ Icc 0 u₁

/-- Outside `[0, u₁]`, a `WavePulse` vanishes identically. -/
theorem WavePulse.k_eq_zero_of_not_mem (P : WavePulse) {u : ℝ} (hu : u ∉ Icc 0 P.u₁) :
    P.k u = 0 := by
  by_contra hne
  exact hu (P.support_subset hne)

/-- By continuity and support in `[0, u₁]`, `k(u) = 0` for all `u ≤ 0` (including `0`). -/
theorem WavePulse.k_eq_zero_of_nonpos (P : WavePulse) {u : ℝ} (hu : u ≤ 0) :
    P.k u = 0 := by
  rcases lt_or_eq_of_le hu with hlt | rfl
  · exact P.k_eq_zero_of_not_mem (fun h => not_le_of_gt hlt h.1)
  · have hseq : Tendsto (fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have hval : ∀ n : ℕ, P.k (-((1 : ℝ) / ((n : ℝ) + 1))) = 0 := fun n =>
      P.k_eq_zero_of_not_mem fun h => by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [h.1]
    have hfn : (P.k ∘ fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1))) = fun _ => 0 := funext hval
    have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (P.k 0)) :=
      hfn ▸ (P.continuous_k.tendsto 0).comp hseq
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- By continuity and support in `[0, u₁]`, `k(u) = 0` for all `u ≥ u₁` (including `u₁`). -/
theorem WavePulse.k_eq_zero_of_ge (P : WavePulse) {u : ℝ} (hu : P.u₁ ≤ u) :
    P.k u = 0 := by
  rcases lt_or_eq_of_le hu with hgt | rfl
  · exact P.k_eq_zero_of_not_mem (fun h => not_le_of_gt hgt h.2)
  · have hseq : Tendsto (fun n : ℕ => P.u₁ + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 P.u₁) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hval : ∀ n : ℕ, P.k (P.u₁ + (1 : ℝ) / ((n : ℝ) + 1)) = 0 := fun n =>
      P.k_eq_zero_of_not_mem fun h => by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [h.2]
    have hfn : (P.k ∘ fun n : ℕ => P.u₁ + (1 : ℝ) / ((n : ℝ) + 1)) = fun _ => 0 := funext hval
    have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (P.k P.u₁)) :=
      hfn ▸ (P.continuous_k.tendsto P.u₁).comp hseq
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Any nonzero `WavePulse` has strictly positive duration `0 < u₁`. -/
theorem WavePulse.u₁_pos_of_ne_zero (P : WavePulse) (hne : ∃ u, P.k u ≠ 0) :
    0 < P.u₁ := by
  obtain ⟨u, hu⟩ := hne
  have hmem : u ∈ Icc 0 P.u₁ := P.support_subset hu
  rcases eq_or_lt_of_le P.u₁_nonneg with hzero | hpos
  · have hu0 : u ≤ 0 := hmem.2.trans hzero.symm.le
    exact (hu (P.k_eq_zero_of_nonpos hu0)).elim
  · exact hpos

/-- Named 1D transverse geodesic-deviation model `ξ''(u) = ± k(u) ξ(u)` across a pulse `P`
(Bondi, Pirani & Robinson 1959; Christodoulou 1991). -/
structure TransverseDeviation (P : WavePulse) where
  /-- Polarization branch (`+1` or `-1`). -/
  pol : Polarization
  /-- Transverse separation `ξ(u)` of two free test particles. -/
  ξ : ℝ → ℝ
  /-- Transverse relative velocity `ξ'(u) = dξ/du`. -/
  ξ' : ℝ → ℝ
  /-- `ξ'` is the retarded-time derivative of `ξ`. -/
  hasDeriv_ξ : ∀ u, HasDerivAt ξ (ξ' u) u
  /-- Transverse geodesic deviation equation `ξ''(u) = ± k(u) ξ(u)` (named physical input). -/
  deviation_eq : ∀ u, HasDerivAt ξ' (pol.sign * P.k u * ξ u) u

theorem TransverseDeviation.continuous_ξ {P : WavePulse} (D : TransverseDeviation P) :
    Continuous D.ξ :=
  continuous_iff_continuousAt.mpr fun u => (D.hasDeriv_ξ u).continuousAt

theorem TransverseDeviation.continuous_ξ' {P : WavePulse} (D : TransverseDeviation P) :
    Continuous D.ξ' :=
  continuous_iff_continuousAt.mpr fun u => (D.deviation_eq u).continuousAt

/-- Pulse integral `∫₀^{u₁} k(u) ξ(u) du` recording the tidal impulse of the wave. -/
def pulseIntegral (P : WavePulse) (ξ : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..P.u₁, P.k u * ξ u

/-- Fundamental theorem of calculus for transverse velocity over any interval `[a, b]`. -/
theorem velocity_sub_eq_integral {P : WavePulse} (D : TransverseDeviation P) (a b : ℝ) :
    D.ξ' b - D.ξ' a = ∫ u in a..b, D.pol.sign * P.k u * D.ξ u := by
  have hcont : Continuous (fun u => D.pol.sign * P.k u * D.ξ u) :=
    (continuous_const.mul P.continuous_k).mul D.continuous_ξ
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => D.deviation_eq u) (hcont.intervalIntegrable a b)).symm

/-- Fundamental theorem of calculus for transverse separation over any interval `[a, b]`. -/
theorem separation_sub_eq_integral {P : WavePulse} (D : TransverseDeviation P) (a b : ℝ) :
    D.ξ b - D.ξ a = ∫ u in a..b, D.ξ' u :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => D.hasDeriv_ξ u) (D.continuous_ξ'.intervalIntegrable a b)).symm

/-- **2a. Memory is written only during passage (`memory_written_only_during_passage`).**
`ξ'` is constant on any convex region where `k = 0`; in particular, nothing is written
before arrival (`u ≤ 0`) or after departure (`u ≥ u₁`), where `ξ` evolves purely inertially. -/
theorem memory_written_only_during_passage {P : WavePulse} (D : TransverseDeviation P) :
    (∀ S : Set ℝ, Convex ℝ S → (∀ u ∈ S, P.k u = 0) →
      ∀ a ∈ S, ∀ b ∈ S, D.ξ' a = D.ξ' b) ∧
    (∀ u ≤ 0, D.ξ' u = D.ξ' 0 ∧ D.ξ u = D.ξ 0 + D.ξ' 0 * u) ∧
    (∀ u ≥ P.u₁, D.ξ' u = D.ξ' P.u₁ ∧ D.ξ u = D.ξ P.u₁ + D.ξ' P.u₁ * (u - P.u₁)) := by
  have hconst : ∀ S : Set ℝ, Convex ℝ S → (∀ u ∈ S, P.k u = 0) →
      ∀ a ∈ S, ∀ b ∈ S, D.ξ' a = D.ξ' b := by
    intro S hS hk a ha b hb
    have hsub : uIcc a b ⊆ S := hS.ordConnected.uIcc_subset ha hb
    have hint : (∫ u in a..b, D.pol.sign * P.k u * D.ξ u) = ∫ _u in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu => by rw [hk u (hsub hu), mul_zero, zero_mul]
    rw [intervalIntegral.integral_zero] at hint
    linarith [velocity_sub_eq_integral D a b]
  refine ⟨hconst, ?_, ?_⟩
  · intro u hu
    have h0_mem : (0 : ℝ) ∈ Iic 0 := mem_Iic.mpr le_rfl
    have hvel : D.ξ' u = D.ξ' 0 :=
      hconst (Iic 0) (convex_Iic 0) (fun s hs => P.k_eq_zero_of_nonpos hs) u hu 0 h0_mem
    refine ⟨hvel, ?_⟩
    have hsep := separation_sub_eq_integral D 0 u
    have hc : (∫ s in (0 : ℝ)..u, D.ξ' s) = (∫ _s in (0 : ℝ)..u, D.ξ' 0) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs0 : s ∈ Iic 0 := by
        rw [uIcc_of_ge hu] at hs
        exact hs.2
      exact hconst (Iic 0) (convex_Iic 0) (fun t ht => P.k_eq_zero_of_nonpos ht) s hs0 0 h0_mem
    rw [hc, intervalIntegral.integral_const, smul_eq_mul] at hsep
    linarith
  · intro u hu
    have hu₁_mem : P.u₁ ∈ Ici P.u₁ := mem_Ici.mpr le_rfl
    have hvel : D.ξ' u = D.ξ' P.u₁ :=
      hconst (Ici P.u₁) (convex_Ici P.u₁) (fun s hs => P.k_eq_zero_of_ge hs) u hu P.u₁ hu₁_mem
    refine ⟨hvel, ?_⟩
    have hsep := separation_sub_eq_integral D P.u₁ u
    have hc : (∫ s in P.u₁..u, D.ξ' s) = (∫ _s in P.u₁..u, D.ξ' P.u₁) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs1 : s ∈ Ici P.u₁ := by
        rw [uIcc_of_le hu] at hs
        exact hs.1
      exact hconst (Ici P.u₁) (convex_Ici P.u₁) (fun t ht => P.k_eq_zero_of_ge ht) s hs1 P.u₁ hu₁_mem
    rw [hc, intervalIntegral.integral_const, smul_eq_mul] at hsep
    linarith

/-- Total velocity kick across `[0, u₁]` equals `± ∫₀^{u₁} k(u) ξ(u) du`. -/
theorem velocity_jump_eq_pulseIntegral {P : WavePulse} (D : TransverseDeviation P) :
    D.ξ' P.u₁ - D.ξ' 0 = D.pol.sign * pulseIntegral P D.ξ := by
  rw [velocity_sub_eq_integral D 0 P.u₁, pulseIntegral]
  simp_rw [mul_assoc]
  exact intervalIntegral.integral_const_mul D.pol.sign (fun u => P.k u * D.ξ u)

/-- Explicit positivity condition on `(P, ξ)` for nonvanishing single-sign pulse memory:
`k ≥ 0` on `[0, u₁]`, `k` is not identically zero, and `ξ > 0` throughout `[0, u₁]`
(no caustic crossing during passage). -/
structure PositivePassage (P : WavePulse) (ξ : ℝ → ℝ) : Prop where
  /-- Nonnegative tidal profile during passage. -/
  k_nonneg : ∀ u ∈ Icc 0 P.u₁, 0 ≤ P.k u
  /-- The wave pulse is not identically zero. -/
  k_nonzero : ∃ u, P.k u ≠ 0
  /-- Particle separation stays strictly positive across `[0, u₁]`. -/
  ξ_pos : ∀ u ∈ Icc 0 P.u₁, 0 < ξ u

/-- Under `PositivePassage`, the pulse integral `∫₀^{u₁} k(u) ξ(u) du` is strictly positive. -/
theorem pulseIntegral_pos {P : WavePulse} {ξ : ℝ → ℝ} (hξ : Continuous ξ)
    (hpos : PositivePassage P ξ) : 0 < pulseIntegral P ξ := by
  have hu₁ : 0 < P.u₁ := P.u₁_pos_of_ne_zero hpos.k_nonzero
  obtain ⟨u₀, hu₀_ne⟩ := hpos.k_nonzero
  have hu₀_mem : u₀ ∈ Icc 0 P.u₁ := P.support_subset hu₀_ne
  have hk_pos : 0 < P.k u₀ :=
    lt_of_le_of_ne (hpos.k_nonneg u₀ hu₀_mem) (Ne.symm hu₀_ne)
  have hcont : ContinuousOn (fun u => P.k u * ξ u) (Icc 0 P.u₁) :=
    (P.continuous_k.mul hξ).continuousOn
  exact intervalIntegral.integral_pos hu₁ hcont
    (fun u hu => mul_nonneg (hpos.k_nonneg u (Ioc_subset_Icc_self hu))
      (hpos.ξ_pos u (Ioc_subset_Icc_self hu)).le)
    ⟨u₀, hu₀_mem, mul_pos hk_pos (hpos.ξ_pos u₀ hu₀_mem)⟩

/-- On the stretching polarization (`pol = .plus`, `ξ'' = +k(u) ξ`), initially comoving
particles with `ξ(0) > 0` and `k ≥ 0` satisfy `ξ(u) ≥ ξ(0) > 0` throughout `[0, u₁]`
without any small-amplitude assumption. -/
theorem stretching_stays_positive {P : WavePulse} (D : TransverseDeviation P)
    (hpol : D.pol = .plus) (hrest : D.ξ' 0 = 0) (hξ0 : 0 < D.ξ 0)
    (hk : ∀ u ∈ Icc 0 P.u₁, 0 ≤ P.k u) :
    ∀ u ∈ Icc 0 P.u₁, D.ξ 0 ≤ D.ξ u := by
  have hpos_all : ∀ u ∈ Icc 0 P.u₁, 0 < D.ξ u := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := Icc 0 P.u₁ ∩ {u | D.ξ u ≤ 0}
    have hS_ne : S.Nonempty := by
      obtain ⟨u, hu, hle⟩ := hnot
      exact ⟨u, hu, hle⟩
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter (isClosed_Iic.preimage D.continuous_ξ)) inter_subset_left
    obtain ⟨u_star, ⟨hu_Icc, hu_le⟩, hu_least⟩ := hS_compact.exists_isLeast hS_ne
    have hu_le' : D.ξ u_star ≤ 0 := hu_le
    have hu_pos : 0 < u_star := by
      rcases eq_or_lt_of_le hu_Icc.1 with h0 | hgt
      · rw [← h0] at hu_le'
        linarith
      · exact hgt
    have hbefore : ∀ s ∈ Ico 0 u_star, 0 < D.ξ s := by
      intro s hs
      by_contra hn
      push Not at hn
      have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hu_Icc.2⟩, hn⟩
      exact not_le_of_gt hs.2 (hu_least hs_mem)
    have hnonneg_star : ∀ s ∈ Icc 0 u_star, 0 ≤ D.ξ s := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | hseq
      · exact (hbefore s ⟨hs.1, hlt⟩).le
      · rw [hseq]
        by_contra hneg
        push Not at hneg
        have hev : ∀ᶠ t in 𝓝 u_star, D.ξ t < 0 :=
          D.continuous_ξ.continuousAt.eventually (gt_mem_nhds hneg)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        let t := max 0 (u_star - δ / 2)
        have ht_Ico : t ∈ Ico 0 u_star := ⟨le_max_left _ _, max_lt hu_pos (by linarith)⟩
        have ht_dist : dist t u_star < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_Ico.2)]
          have : u_star - δ / 2 ≤ t := le_max_right _ _
          linarith
        exact not_lt_of_ge (hbefore t ht_Ico).le (hball ht_dist)
    have hvel_nonneg : ∀ t ∈ Icc 0 u_star, 0 ≤ D.ξ' t := by
      intro t ht
      have hv := velocity_sub_eq_integral D 0 t
      rw [hrest, sub_zero, hpol, Polarization.sign] at hv
      rw [hv]
      exact intervalIntegral.integral_nonneg ht.1 fun s hs =>
        mul_nonneg
          (by linarith [hk s ⟨hs.1, (hs.2.trans ht.2).trans hu_Icc.2⟩])
          (hnonneg_star s ⟨hs.1, hs.2.trans ht.2⟩)
    have hsep := separation_sub_eq_integral D 0 u_star
    have hint : 0 ≤ ∫ t in (0 : ℝ)..u_star, D.ξ' t :=
      intervalIntegral.integral_nonneg hu_pos.le hvel_nonneg
    linarith
  intro u hu
  have hvel_nonneg : ∀ t ∈ Icc 0 u, 0 ≤ D.ξ' t := by
    intro t ht
    have hv := velocity_sub_eq_integral D 0 t
    rw [hrest, sub_zero, hpol, Polarization.sign] at hv
    rw [hv]
    exact intervalIntegral.integral_nonneg ht.1 fun s hs =>
      mul_nonneg
        (by linarith [hk s ⟨hs.1, (hs.2.trans ht.2).trans hu.2⟩])
        (hpos_all s ⟨hs.1, (hs.2.trans ht.2).trans hu.2⟩).le
  have hsep := separation_sub_eq_integral D 0 u
  have hint : 0 ≤ ∫ t in (0 : ℝ)..u, D.ξ' t :=
    intervalIntegral.integral_nonneg hu.1 hvel_nonneg
  linarith

/-- **2b. Permanent velocity memory (`memory_permanent`).**
For initially comoving particles (`ξ'(0) = 0`) satisfying `PositivePassage P D.ξ`,
the post-pulse velocity `ξ'(u)` (`u ≥ u₁`) is constant and strictly nonzero, and the
transverse separation `ξ(u) = ξ(u₁) + ξ'(u₁)(u - u₁)` changes linearly forever. -/
theorem memory_permanent {P : WavePulse} (D : TransverseDeviation P)
    (hrest : D.ξ' 0 = 0) (hpos : PositivePassage P D.ξ) :
    D.ξ' P.u₁ ≠ 0 ∧
      ∀ u ≥ P.u₁, D.ξ' u = D.ξ' P.u₁ ∧ D.ξ' u ≠ 0 ∧
        D.ξ u = D.ξ P.u₁ + D.ξ' P.u₁ * (u - P.u₁) := by
  have hint_pos : 0 < pulseIntegral P D.ξ := pulseIntegral_pos D.continuous_ξ hpos
  have hjump := velocity_jump_eq_pulseIntegral D
  rw [hrest, sub_zero] at hjump
  have hne : D.ξ' P.u₁ ≠ 0 := by
    rw [hjump]
    exact mul_ne_zero D.pol.sign_ne_zero hint_pos.ne'
  refine ⟨hne, fun u hu => ?_⟩
  obtain ⟨hvel, hlin⟩ := (memory_written_only_during_passage D).2.2 u hu
  exact ⟨hvel, hvel ▸ hne, hlin⟩

/-- Unconditional velocity memory on the stretching polarization (`pol = .plus`):
any nonzero nonnegative pulse `k ≥ 0` on initially comoving particles with `ξ(0) > 0`
produces strictly positive permanent relative velocity `ξ'(u) = ξ'(u₁) > 0` for `u ≥ u₁`. -/
theorem memory_permanent_plus {P : WavePulse} (D : TransverseDeviation P)
    (hpol : D.pol = .plus) (hrest : D.ξ' 0 = 0) (hξ0 : 0 < D.ξ 0)
    (hk_nonneg : ∀ u ∈ Icc 0 P.u₁, 0 ≤ P.k u) (hk_nonzero : ∃ u, P.k u ≠ 0) :
    0 < D.ξ' P.u₁ ∧
      ∀ u ≥ P.u₁, D.ξ' u = D.ξ' P.u₁ ∧ D.ξ u = D.ξ P.u₁ + D.ξ' P.u₁ * (u - P.u₁) := by
  have hstay := stretching_stays_positive D hpol hrest hξ0 hk_nonneg
  have hpos : PositivePassage P D.ξ :=
    ⟨hk_nonneg, hk_nonzero, fun u hu => lt_of_lt_of_le hξ0 (hstay u hu)⟩
  have hint_pos : 0 < pulseIntegral P D.ξ := pulseIntegral_pos D.continuous_ξ hpos
  have hjump := velocity_jump_eq_pulseIntegral D
  rw [hrest, sub_zero, hpol, Polarization.sign, one_mul] at hjump
  refine ⟨hjump.symm ▸ hint_pos, fun u hu => ?_⟩
  exact (memory_written_only_during_passage D).2.2 u hu

/-- Exact post-pulse displacement formula via integration by parts:
`ξ(u₁) - ξ(0) - u₁ ξ'(0) = ± ∫₀^{u₁} (u₁ - s) k(s) ξ(s) ds`. -/
theorem separation_at_end_eq_moment {P : WavePulse} (D : TransverseDeviation P) :
    D.ξ P.u₁ - D.ξ 0 - P.u₁ * D.ξ' 0 =
      D.pol.sign * ∫ s in (0 : ℝ)..P.u₁, (P.u₁ - s) * (P.k s * D.ξ s) := by
  let F : ℝ → ℝ := fun s => (P.u₁ - s) * D.ξ' s + D.ξ s
  have hF : ∀ s, HasDerivAt F ((P.u₁ - s) * (D.pol.sign * P.k s * D.ξ s)) s := by
    intro s
    have h1 := (hasDerivAt_const s P.u₁).sub (hasDerivAt_id s)
    have hprod := (h1.mul (D.deviation_eq s)).add (D.hasDeriv_ξ s)
    convert hprod using 1
    · rfl
    · change (P.u₁ - s) * (D.pol.sign * P.k s * D.ξ s) =
        (0 - 1) * D.ξ' s + (P.u₁ - s) * (D.pol.sign * P.k s * D.ξ s) + D.ξ' s
      ring
  have hcont : Continuous (fun s => (P.u₁ - s) * (D.pol.sign * P.k s * D.ξ s)) :=
    (continuous_const.sub continuous_id).mul
      ((continuous_const.mul P.continuous_k).mul D.continuous_ξ)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hF s) (hcont.intervalIntegrable 0 P.u₁)
  have hrew : (∫ s in (0 : ℝ)..P.u₁, (P.u₁ - s) * (D.pol.sign * P.k s * D.ξ s)) =
      D.pol.sign * ∫ s in (0 : ℝ)..P.u₁, (P.u₁ - s) * (P.k s * D.ξ s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [hrew] at hint
  dsimp [F] at hint
  linarith

/-- **2c. Displacement memory (`displacement_memory`, the `ξ' = 0` special case).**
For initially comoving particles (`ξ'(0) = 0`), the post-pulse velocity `ξ'(u)` vanishes
for `u ≥ u₁` **if and only if** the net tidal impulse `pulseIntegral P D.ξ` vanishes.
Under that balanced-impulse condition, `ξ(u) = ξ(u₁)` is constant for all `u ≥ u₁` with
permanent static displacement `ξ(u) - ξ(0) = -pol.sign * ∫₀^{u₁} s k(s) ξ(s) ds`
(nonzero whenever the first moment `∫₀^{u₁} s k(s) ξ(s) ds ≠ 0`). -/
theorem displacement_memory {P : WavePulse} (D : TransverseDeviation P) (hrest : D.ξ' 0 = 0) :
    ((∀ u ≥ P.u₁, D.ξ' u = 0) ↔ pulseIntegral P D.ξ = 0) ∧
    (pulseIntegral P D.ξ = 0 →
      ∀ u ≥ P.u₁, D.ξ' u = 0 ∧ D.ξ u = D.ξ P.u₁ ∧
        D.ξ u - D.ξ 0 = -D.pol.sign * ∫ s in (0 : ℝ)..P.u₁, s * (P.k s * D.ξ s)) := by
  have hjump := velocity_jump_eq_pulseIntegral D
  rw [hrest, sub_zero] at hjump
  have hiff : (∀ u ≥ P.u₁, D.ξ' u = 0) ↔ pulseIntegral P D.ξ = 0 := by
    constructor
    · intro hz
      have h1 := hz P.u₁ le_rfl
      rw [h1] at hjump
      exact (mul_eq_zero.mp hjump.symm).resolve_left D.pol.sign_ne_zero
    · intro hz u hu
      obtain ⟨hvel, _⟩ := (memory_written_only_during_passage D).2.2 u hu
      rw [hvel, hjump, hz, mul_zero]
  refine ⟨hiff, fun hz u hu => ?_⟩
  have hvel0 : D.ξ' P.u₁ = 0 := by rw [hjump, hz, mul_zero]
  obtain ⟨hvel, hlin⟩ := (memory_written_only_during_passage D).2.2 u hu
  rw [hvel0, zero_mul, add_zero] at hlin
  refine ⟨hvel.trans hvel0, hlin, ?_⟩
  have hmom := separation_at_end_eq_moment D
  rw [hrest, mul_zero, sub_zero] at hmom
  have hcont_kξ : Continuous (fun s => P.k s * D.ξ s) := P.continuous_k.mul D.continuous_ξ
  have hint_sub : (∫ s in (0 : ℝ)..P.u₁, (P.u₁ - s) * (P.k s * D.ξ s)) =
      P.u₁ * pulseIntegral P D.ξ - ∫ s in (0 : ℝ)..P.u₁, s * (P.k s * D.ξ s) := by
    have heq : (fun s => (P.u₁ - s) * (P.k s * D.ξ s)) =
        fun s => P.u₁ * (P.k s * D.ξ s) - s * (P.k s * D.ξ s) := by
      funext s; ring
    have hi₁ : IntervalIntegrable (fun s => P.u₁ * (P.k s * D.ξ s)) volume 0 P.u₁ :=
      (show Continuous fun s => P.u₁ * (P.k s * D.ξ s) from continuous_const.mul hcont_kξ).intervalIntegrable 0 P.u₁
    have hi₂ : IntervalIntegrable (fun s => s * (P.k s * D.ξ s)) volume 0 P.u₁ :=
      (show Continuous fun s => s * (P.k s * D.ξ s) from continuous_id.mul hcont_kξ).intervalIntegrable 0 P.u₁
    rw [heq, intervalIntegral.integral_sub hi₁ hi₂, intervalIntegral.integral_const_mul, pulseIntegral]
  rw [hlin]
  rw [hint_sub, hz, mul_zero, zero_sub] at hmom
  linarith

/-! ## 3. Memory as a low-dimensional record of the wave (`memory_is_a_record`) -/

/-- **3a. Memory is a record (`memory_is_a_record`).**
1. At every post-passage time `u ≥ u₁`, the velocity `ξ'(u)` (given `ξ'(0)` and `pol`)
   uniquely determines the pulse integral `∫₀^{u₁} k(s) ξ(s) ds = pol.sign * (ξ'(u) - ξ'(0))`.
2. Any two wave pulses with the same polarization, initial velocity `ξ₁'(0) = ξ₂'(0)`, and
   equal pulse integrals `∫ k₁ ξ₁ = ∫ k₂ ξ₂` leave the exact same post-passage velocity
   record `ξ₁'(u) = ξ₂'(u)` for all `u ≥ max u₁₁ u₁₂`. -/
theorem memory_is_a_record :
    (∀ {P : WavePulse} (D : TransverseDeviation P) {u : ℝ}, P.u₁ ≤ u →
      pulseIntegral P D.ξ = D.pol.sign * (D.ξ' u - D.ξ' 0)) ∧
    (∀ {P₁ P₂ : WavePulse} (D₁ : TransverseDeviation P₁) (D₂ : TransverseDeviation P₂),
      D₁.pol = D₂.pol → D₁.ξ' 0 = D₂.ξ' 0 →
      ((D₁.ξ' P₁.u₁ = D₂.ξ' P₂.u₁ ↔ pulseIntegral P₁ D₁.ξ = pulseIntegral P₂ D₂.ξ) ∧
        (pulseIntegral P₁ D₁.ξ = pulseIntegral P₂ D₂.ξ →
          ∀ u ≥ max P₁.u₁ P₂.u₁, D₁.ξ' u = D₂.ξ' u))) := by
  refine ⟨?_, ?_⟩
  · intro P D u hu
    obtain ⟨hvel, _⟩ := (memory_written_only_during_passage D).2.2 u hu
    have hjump := velocity_jump_eq_pulseIntegral D
    rw [hvel, hjump, ← mul_assoc, D.pol.sign_sq, one_mul]
  · intro P₁ P₂ D₁ D₂ hpol hv0
    have hj₁ := velocity_jump_eq_pulseIntegral D₁
    have hj₂ := velocity_jump_eq_pulseIntegral D₂
    have heq_iff : D₁.ξ' P₁.u₁ = D₂.ξ' P₂.u₁ ↔
        pulseIntegral P₁ D₁.ξ = pulseIntegral P₂ D₂.ξ := by
      constructor
      · intro hfin
        have hsub : D₁.ξ' P₁.u₁ - D₁.ξ' 0 = D₂.ξ' P₂.u₁ - D₂.ξ' 0 := by rw [hfin, hv0]
        rw [hj₁, hj₂, hpol] at hsub
        exact mul_left_cancel₀ D₂.pol.sign_ne_zero hsub
      · intro hint
        have h1 : D₁.ξ' P₁.u₁ = D₁.ξ' 0 + D₁.pol.sign * pulseIntegral P₁ D₁.ξ := by linarith
        have h2 : D₂.ξ' P₂.u₁ = D₂.ξ' 0 + D₂.pol.sign * pulseIntegral P₂ D₂.ξ := by linarith
        rw [h1, h2, hv0, hpol, hint]
    refine ⟨heq_iff, fun hint u hu => ?_⟩
    obtain ⟨hv₁, _⟩ := (memory_written_only_during_passage D₁).2.2 u ((le_max_left _ _).trans hu)
    obtain ⟨hv₂, _⟩ := (memory_written_only_during_passage D₂).2.2 u ((le_max_right _ _).trans hu)
    rw [hv₁, hv₂, heq_iff.mpr hint]

/-! ### Explicit non-injectivity witness: distinct wave profiles leaving the same record -/

private def clamp01 (u : ℝ) : ℝ := max 0 (min u 1)

private theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem clamp01_bounds (u : ℝ) : 0 ≤ clamp01 u ∧ clamp01 u ≤ 1 :=
  ⟨le_max_left 0 _, max_le (by norm_num) (min_le_right u 1)⟩

private theorem clamp01_of_nonpos {u : ℝ} (hu : u ≤ 0) : clamp01 u = 0 :=
  max_eq_left (min_le_of_left_le hu)

private theorem clamp01_of_ge_one {u : ℝ} (hu : 1 ≤ u) : clamp01 u = 1 := by
  simp [clamp01, min_eq_right hu]

private theorem clamp01_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clamp01 u = u := by
  simp [clamp01, min_eq_left hu.2, max_eq_right hu.1]

private theorem hasDerivAt_integral_zero {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, f x) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
    (hf.stronglyMeasurableAtFilter volume (𝓝 u)) hf.continuousAt

/-- **3b. The record holds a reduction of the wave, not the wave (`distinct_pulses_same_record`).**
For each polarization `pol`, there exist two distinct wave pulses `P₁, P₂`
supported on `[0, 1]` (`P₁.k ≠ P₂.k`) and exact trajectories `D₁, D₂` starting from the
identical pre-pulse state (`ξ = 1, ξ' = 0` for `u ≤ 0`) whose pulse integrals agree and
whose post-passage velocity records `ξ'(u)` are identical for all `u ≥ 1`. -/
theorem distinct_pulses_same_record (pol : Polarization) :
    ∃ (P₁ P₂ : WavePulse) (D₁ : TransverseDeviation P₁) (D₂ : TransverseDeviation P₂),
      P₁.u₁ = 1 ∧ P₂.u₁ = 1 ∧ P₁.k ≠ P₂.k ∧
      D₁.pol = pol ∧ D₂.pol = pol ∧
      (∀ u ≤ 0, D₁.ξ u = 1 ∧ D₂.ξ u = 1 ∧ D₁.ξ' u = 0 ∧ D₂.ξ' u = 0) ∧
      pulseIntegral P₁ D₁.ξ = pulseIntegral P₂ D₂.ξ ∧
      (∀ u ≥ 1, D₁.ξ' u = D₂.ξ' u) := by
  let s : ℝ := (1 / 100 : ℝ) * pol.sign
  let a₁ : ℝ → ℝ := fun u => s * (6 * clamp01 u * (1 - clamp01 u))
  let a₂ : ℝ → ℝ := fun u => s * (30 * clamp01 u ^ 2 * (1 - clamp01 u) ^ 2)
  have ha₁_cont : Continuous a₁ :=
    continuous_const.mul ((continuous_const.mul continuous_clamp01).mul
      (continuous_const.sub continuous_clamp01))
  have ha₂_cont : Continuous a₂ :=
    continuous_const.mul ((continuous_const.mul (continuous_clamp01.pow 2)).mul
      ((continuous_const.sub continuous_clamp01).pow 2))
  let v₁ : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, a₁ x
  let v₂ : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, a₂ x
  have hv₁_deriv : ∀ u, HasDerivAt v₁ (a₁ u) u := hasDerivAt_integral_zero ha₁_cont
  have hv₂_deriv : ∀ u, HasDerivAt v₂ (a₂ u) u := hasDerivAt_integral_zero ha₂_cont
  have hv₁_cont : Continuous v₁ := continuous_iff_continuousAt.mpr fun u => (hv₁_deriv u).continuousAt
  have hv₂_cont : Continuous v₂ := continuous_iff_continuousAt.mpr fun u => (hv₂_deriv u).continuousAt
  let ξ₁ : ℝ → ℝ := fun u => 1 + ∫ x in (0 : ℝ)..u, v₁ x
  let ξ₂ : ℝ → ℝ := fun u => 1 + ∫ x in (0 : ℝ)..u, v₂ x
  have hξ₁_deriv : ∀ u, HasDerivAt ξ₁ (v₁ u) u := fun u => by
    convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_integral_zero hv₁_cont u) using 1
    ring
  have hξ₂_deriv : ∀ u, HasDerivAt ξ₂ (v₂ u) u := fun u => by
    convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_integral_zero hv₂_cont u) using 1
    ring
  have hξ₁_cont : Continuous ξ₁ := continuous_iff_continuousAt.mpr fun u => (hξ₁_deriv u).continuousAt
  have hξ₂_cont : Continuous ξ₂ := continuous_iff_continuousAt.mpr fun u => (hξ₂_deriv u).continuousAt
  have ha₁_outside : ∀ u, u ∉ Icc (0 : ℝ) 1 → a₁ u = 0 := by
    intro u hu
    rcases lt_or_ge u 0 with hlt | hge
    · simp [a₁, clamp01_of_nonpos hlt.le]
    · have hgt : 1 < u := lt_of_not_ge fun hle => hu ⟨hge, hle⟩
      simp [a₁, clamp01_of_ge_one hgt.le]
  have ha₂_outside : ∀ u, u ∉ Icc (0 : ℝ) 1 → a₂ u = 0 := by
    intro u hu
    rcases lt_or_ge u 0 with hlt | hge
    · simp [a₂, clamp01_of_nonpos hlt.le]
    · have hgt : 1 < u := lt_of_not_ge fun hle => hu ⟨hge, hle⟩
      simp [a₂, clamp01_of_ge_one hgt.le]
  have ha_bound : ∀ u, -(1 / 2 : ℝ) ≤ a₁ u ∧ a₁ u ≤ 1 / 2 ∧
      -(1 / 2 : ℝ) ≤ a₂ u ∧ a₂ u ≤ 1 / 2 := by
    intro u
    obtain ⟨hc0, hc1⟩ := clamp01_bounds u
    have hp₁ : 0 ≤ 6 * clamp01 u * (1 - clamp01 u) :=
      mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)
    have hp₁_hi : 6 * clamp01 u * (1 - clamp01 u) ≤ 6 := by nlinarith
    have hp₂ : 0 ≤ 30 * clamp01 u ^ 2 * (1 - clamp01 u) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    have hsq1 : clamp01 u ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
    have hsq2 : (1 - clamp01 u) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hp₂_hi : 30 * clamp01 u ^ 2 * (1 - clamp01 u) ^ 2 ≤ 30 := by nlinarith
    dsimp [a₁, a₂, s]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (cases pol <;> simp [Polarization.sign] <;> linarith)
  have hv_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      -(1 / 2 : ℝ) ≤ v₁ t ∧ v₁ t ≤ 1 / 2 ∧ -(1 / 2 : ℝ) ≤ v₂ t ∧ v₂ t ≤ 1 / 2 := by
    intro t ht
    have hlo₁ : ∫ _x in (0 : ℝ)..t, (-(1 / 2 : ℝ)) ≤ v₁ t :=
      intervalIntegral.integral_mono_on ht.1 (continuous_const.intervalIntegrable 0 t)
        (ha₁_cont.intervalIntegrable 0 t) fun x _ => (ha_bound x).1
    have hhi₁ : v₁ t ≤ ∫ _x in (0 : ℝ)..t, (1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on ht.1 (ha₁_cont.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) fun x _ => (ha_bound x).2.1
    have hlo₂ : ∫ _x in (0 : ℝ)..t, (-(1 / 2 : ℝ)) ≤ v₂ t :=
      intervalIntegral.integral_mono_on ht.1 (continuous_const.intervalIntegrable 0 t)
        (ha₂_cont.intervalIntegrable 0 t) fun x _ => (ha_bound x).2.2.1
    have hhi₂ : v₂ t ≤ ∫ _x in (0 : ℝ)..t, (1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on ht.1 (ha₂_cont.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) fun x _ => (ha_bound x).2.2.2
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo₁ hhi₁ hlo₂ hhi₂
    exact ⟨by nlinarith [ht.2], by nlinarith [ht.2], by nlinarith [ht.2], by nlinarith [ht.2]⟩
  have hξ_bound : ∀ u ∈ Icc (0 : ℝ) 1,
      1 / 2 ≤ ξ₁ u ∧ ξ₁ u ≤ 3 / 2 ∧ 1 / 2 ≤ ξ₂ u ∧ ξ₂ u ≤ 3 / 2 := by
    intro u hu
    have hsub : Icc 0 u ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans hu.2⟩
    have hlo₁ : ∫ _x in (0 : ℝ)..u, (-(1 / 2 : ℝ)) ≤ ∫ x in (0 : ℝ)..u, v₁ x :=
      intervalIntegral.integral_mono_on hu.1 (continuous_const.intervalIntegrable 0 u)
        (hv₁_cont.intervalIntegrable 0 u) fun x hx => (hv_bound x (hsub hx)).1
    have hhi₁ : ∫ x in (0 : ℝ)..u, v₁ x ≤ ∫ _x in (0 : ℝ)..u, (1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on hu.1 (hv₁_cont.intervalIntegrable 0 u)
        (continuous_const.intervalIntegrable 0 u) fun x hx => (hv_bound x (hsub hx)).2.1
    have hlo₂ : ∫ _x in (0 : ℝ)..u, (-(1 / 2 : ℝ)) ≤ ∫ x in (0 : ℝ)..u, v₂ x :=
      intervalIntegral.integral_mono_on hu.1 (continuous_const.intervalIntegrable 0 u)
        (hv₂_cont.intervalIntegrable 0 u) fun x hx => (hv_bound x (hsub hx)).2.2.1
    have hhi₂ : ∫ x in (0 : ℝ)..u, v₂ x ≤ ∫ _x in (0 : ℝ)..u, (1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on hu.1 (hv₂_cont.intervalIntegrable 0 u)
        (continuous_const.intervalIntegrable 0 u) fun x hx => (hv_bound x (hsub hx)).2.2.2
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo₁ hhi₁ hlo₂ hhi₂
    dsimp [ξ₁, ξ₂]
    exact ⟨by nlinarith [hu.2], by nlinarith [hu.2], by nlinarith [hu.2], by nlinarith [hu.2]⟩
  let den₁ : ℝ → ℝ := fun u => max (1 / 4) (ξ₁ u)
  let den₂ : ℝ → ℝ := fun u => max (1 / 4) (ξ₂ u)
  have hden₁_ne : ∀ u, den₁ u ≠ 0 := fun u => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hden₂_ne : ∀ u, den₂ u ≠ 0 := fun u => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  let k₁ : ℝ → ℝ := fun u => pol.sign * a₁ u / den₁ u
  let k₂ : ℝ → ℝ := fun u => pol.sign * a₂ u / den₂ u
  let P₁ : WavePulse := {
    k := k₁
    u₁ := 1
    u₁_nonneg := by norm_num
    continuous_k := (continuous_const.mul ha₁_cont).div (continuous_const.max hξ₁_cont) hden₁_ne
    support_subset := fun u hu => by
      by_contra hnot
      exact hu (by simp [k₁, ha₁_outside u hnot])
  }
  let P₂ : WavePulse := {
    k := k₂
    u₁ := 1
    u₁_nonneg := by norm_num
    continuous_k := (continuous_const.mul ha₂_cont).div (continuous_const.max hξ₂_cont) hden₂_ne
    support_subset := fun u hu => by
      by_contra hnot
      exact hu (by simp [k₂, ha₂_outside u hnot])
  }
  have heq₁ : ∀ u, pol.sign * P₁.k u * ξ₁ u = a₁ u := by
    intro u
    change pol.sign * (pol.sign * a₁ u / den₁ u) * ξ₁ u = a₁ u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · have hd : den₁ u = ξ₁ u := max_eq_right (by linarith [(hξ_bound u hu).1])
      have hne : ξ₁ u ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hξ_bound u hu).1)
      rw [hd]
      calc
        pol.sign * (pol.sign * a₁ u / ξ₁ u) * ξ₁ u =
            (pol.sign * pol.sign) * a₁ u * (ξ₁ u / ξ₁ u) := by ring
        _ = a₁ u := by rw [pol.sign_sq, div_self hne]; ring
    · simp [ha₁_outside u hu]
  have heq₂ : ∀ u, pol.sign * P₂.k u * ξ₂ u = a₂ u := by
    intro u
    change pol.sign * (pol.sign * a₂ u / den₂ u) * ξ₂ u = a₂ u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · have hd : den₂ u = ξ₂ u := max_eq_right (by linarith [(hξ_bound u hu).2.2.1])
      have hne : ξ₂ u ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hξ_bound u hu).2.2.1)
      rw [hd]
      calc
        pol.sign * (pol.sign * a₂ u / ξ₂ u) * ξ₂ u =
            (pol.sign * pol.sign) * a₂ u * (ξ₂ u / ξ₂ u) := by ring
        _ = a₂ u := by rw [pol.sign_sq, div_self hne]; ring
    · simp [ha₂_outside u hu]
  let D₁ : TransverseDeviation P₁ := ⟨pol, ξ₁, v₁, hξ₁_deriv, fun u => heq₁ u ▸ hv₁_deriv u⟩
  let D₂ : TransverseDeviation P₂ := ⟨pol, ξ₂, v₂, hξ₂_deriv, fun u => heq₂ u ▸ hv₂_deriv u⟩
  have hk_ne : P₁.k ≠ P₂.k := by
    intro hk_eq
    have hmem20 : (1 / 20 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hb20 := hξ_bound (1 / 20) hmem20
    have hq₁ : P₁.k (1 / 20) * ξ₁ (1 / 20) = 57 / 20000 := by
      have h := congrArg (fun x => pol.sign * x) (heq₁ (1 / 20))
      have hcl : clamp01 (1 / 20) = 1 / 20 := clamp01_of_mem hmem20
      have ha_val : pol.sign * a₁ (1 / 20) = 57 / 20000 := by
        dsimp [a₁, s]
        rw [hcl]
        calc
          pol.sign * (1 / 100 * pol.sign * (6 * (1 / 20) * (1 - 1 / 20))) =
              (pol.sign * pol.sign) * (57 / 20000) := by ring
          _ = 57 / 20000 := by rw [pol.sign_sq, one_mul]
      have lhs_eq : pol.sign * (pol.sign * P₁.k (1 / 20) * ξ₁ (1 / 20)) =
          P₁.k (1 / 20) * ξ₁ (1 / 20) := by
        calc
          pol.sign * (pol.sign * P₁.k (1 / 20) * ξ₁ (1 / 20)) =
              (pol.sign * pol.sign) * (P₁.k (1 / 20) * ξ₁ (1 / 20)) := by ring
          _ = P₁.k (1 / 20) * ξ₁ (1 / 20) := by rw [pol.sign_sq, one_mul]
      linarith
    have hq₂ : P₂.k (1 / 20) * ξ₂ (1 / 20) = 1083 / 1600000 := by
      have h := congrArg (fun x => pol.sign * x) (heq₂ (1 / 20))
      have hcl : clamp01 (1 / 20) = 1 / 20 := clamp01_of_mem hmem20
      have ha_val : pol.sign * a₂ (1 / 20) = 1083 / 1600000 := by
        dsimp [a₂, s]
        rw [hcl]
        calc
          pol.sign * (1 / 100 * pol.sign * (30 * (1 / 20) ^ 2 * (1 - 1 / 20) ^ 2)) =
              (pol.sign * pol.sign) * (1083 / 1600000) := by ring
          _ = 1083 / 1600000 := by rw [pol.sign_sq, one_mul]
      have lhs_eq : pol.sign * (pol.sign * P₂.k (1 / 20) * ξ₂ (1 / 20)) =
          P₂.k (1 / 20) * ξ₂ (1 / 20) := by
        calc
          pol.sign * (pol.sign * P₂.k (1 / 20) * ξ₂ (1 / 20)) =
              (pol.sign * pol.sign) * (P₂.k (1 / 20) * ξ₂ (1 / 20)) := by ring
          _ = P₂.k (1 / 20) * ξ₂ (1 / 20) := by rw [pol.sign_sq, one_mul]
      linarith
    have hsame : P₁.k (1 / 20) = P₂.k (1 / 20) := congrFun hk_eq (1 / 20)
    rw [← hsame] at hq₂
    have hk_nonneg : 0 ≤ P₁.k (1 / 20) := by
      by_contra hneg
      push Not at hneg
      have : P₁.k (1 / 20) * ξ₁ (1 / 20) < 0 :=
        mul_neg_of_neg_of_pos hneg (lt_of_lt_of_le (by norm_num) hb20.1)
      linarith
    have hlo_k : 57 / 20000 ≤ P₁.k (1 / 20) * (3 / 2) := by
      rw [← hq₁]
      exact mul_le_mul_of_nonneg_left hb20.2.1 hk_nonneg
    have hhi_k : P₁.k (1 / 20) * (1 / 2) ≤ 1083 / 1600000 := by
      rw [← hq₂]
      exact mul_le_mul_of_nonneg_left hb20.2.2.1 hk_nonneg
    linarith
  have hpre : ∀ u ≤ 0, D₁.ξ u = 1 ∧ D₂.ξ u = 1 ∧ D₁.ξ' u = 0 ∧ D₂.ξ' u = 0 := by
    intro u hu
    have hv₁0 : v₁ u = 0 := by
      have hc : (∫ x in (0 : ℝ)..u, a₁ x) = ∫ _x in (0 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_ge hu] at hx
        simp [a₁, clamp01_of_nonpos hx.2]
      simpa [v₁] using hc
    have hv₂0 : v₂ u = 0 := by
      have hc : (∫ x in (0 : ℝ)..u, a₂ x) = ∫ _x in (0 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_ge hu] at hx
        simp [a₂, clamp01_of_nonpos hx.2]
      simpa [v₂] using hc
    have hξ₁0 : ξ₁ u = 1 := by
      have hc : (∫ x in (0 : ℝ)..u, v₁ x) = ∫ _x in (0 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_ge hu] at hx
        have hx0 : x ≤ 0 := hx.2
        have : v₁ x = 0 := by
          have hc' : (∫ t in (0 : ℝ)..x, a₁ t) = ∫ _t in (0 : ℝ)..x, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_ge hx0] at ht
            simp [a₁, clamp01_of_nonpos ht.2]
          simpa [v₁] using hc'
        exact this
      dsimp [ξ₁]; rw [hc, intervalIntegral.integral_zero, add_zero]
    have hξ₂0 : ξ₂ u = 1 := by
      have hc : (∫ x in (0 : ℝ)..u, v₂ x) = ∫ _x in (0 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_ge hu] at hx
        have hx0 : x ≤ 0 := hx.2
        have : v₂ x = 0 := by
          have hc' : (∫ t in (0 : ℝ)..x, a₂ t) = ∫ _t in (0 : ℝ)..x, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_ge hx0] at ht
            simp [a₂, clamp01_of_nonpos ht.2]
          simpa [v₂] using hc'
        exact this
      dsimp [ξ₂]; rw [hc, intervalIntegral.integral_zero, add_zero]
    exact ⟨hξ₁0, hξ₂0, hv₁0, hv₂0⟩
  have hv₁_one : v₁ 1 = s := by
    let F₁ : ℝ → ℝ := fun x => s * (3 * x ^ 2 - 2 * x ^ 3)
    have hF₁ : ∀ x, HasDerivAt F₁ (s * (6 * x * (1 - x))) x := fun x => by
      have hp := (((hasDerivAt_pow 2 x).const_mul 3).sub
        ((hasDerivAt_pow 3 x).const_mul 2)).const_mul s
      convert hp using 1; ring
    have hc : (∫ x in (0 : ℝ)..1, a₁ x) = ∫ x in (0 : ℝ)..1, s * (6 * x * (1 - x)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      simp [a₁, clamp01_of_mem hx]
    have hcont : Continuous (fun x : ℝ => s * (6 * x * (1 - x))) :=
      continuous_const.mul ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))
    change (∫ x in (0 : ℝ)..1, a₁ x) = s
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF₁ x) (hcont.intervalIntegrable 0 1)]
    dsimp [F₁]; ring
  have hv₂_one : v₂ 1 = s := by
    let F₂ : ℝ → ℝ := fun x => s * (10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5)
    have hF₂ : ∀ x, HasDerivAt F₂ (s * (30 * x ^ 2 * (1 - x) ^ 2)) x := fun x => by
      have hp := ((((hasDerivAt_pow 3 x).const_mul 10).sub
        ((hasDerivAt_pow 4 x).const_mul 15)).add
        ((hasDerivAt_pow 5 x).const_mul 6)).const_mul s
      convert hp using 1; ring
    have hc : (∫ x in (0 : ℝ)..1, a₂ x) = ∫ x in (0 : ℝ)..1, s * (30 * x ^ 2 * (1 - x) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      simp [a₂, clamp01_of_mem hx]
    have hcont : Continuous (fun x : ℝ => s * (30 * x ^ 2 * (1 - x) ^ 2)) :=
      continuous_const.mul ((continuous_const.mul (continuous_pow 2)).mul
        ((continuous_const.sub continuous_id).pow 2))
    change (∫ x in (0 : ℝ)..1, a₂ x) = s
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF₂ x) (hcont.intervalIntegrable 0 1)]
    dsimp [F₂]; ring
  have hrec := memory_is_a_record.2 D₁ D₂ rfl ((hpre 0 le_rfl).2.2.1.trans (hpre 0 le_rfl).2.2.2.symm)
  have hint_eq : pulseIntegral P₁ D₁.ξ = pulseIntegral P₂ D₂.ξ :=
    hrec.1.mp (hv₁_one.trans hv₂_one.symm)
  have hpost : ∀ u ≥ 1, D₁.ξ' u = D₂.ξ' u := fun u hu =>
    hrec.2 hint_eq u (by simpa [P₁, P₂] using hu)
  exact ⟨P₁, P₂, D₁, D₂, rfl, rfl, hk_ne, rfl, rfl, hpre, hint_eq, hpost⟩

end

end Unification.WaveMemory

#print axioms Unification.WaveMemory.D_coord
#print axioms Unification.WaveMemory.ev_liftU
#print axioms Unification.WaveMemory.D_liftU_of_ne_zero
#print axioms Unification.WaveMemory.brinkmannMatrix_mul_inv
#print axioms Unification.WaveMemory.brinkmannInv_mul_matrix
#print axioms Unification.WaveMemory.brinkmannMatrix_isSymm
#print axioms Unification.WaveMemory.brinkmannMatrix_det_ne_zero
#print axioms Unification.WaveMemory.brinkmannMetric_g
#print axioms Unification.WaveMemory.brinkmannMetric_inv
#print axioms Unification.WaveMemory.brinkmann_gamma_zero
#print axioms Unification.WaveMemory.brinkmann_gamma_one
#print axioms Unification.WaveMemory.brinkmann_gamma_two
#print axioms Unification.WaveMemory.brinkmann_gamma_three
#print axioms Unification.WaveMemory.brinkmann_ricci
#print axioms Unification.WaveMemory.brinkmann_riemann_x
#print axioms Unification.WaveMemory.brinkmann_riemann_y
#print axioms Unification.WaveMemory.quadrupolePotential_D1
#print axioms Unification.WaveMemory.quadrupolePotential_D2_D2
#print axioms Unification.WaveMemory.quadrupolePotential_D3_D3
#print axioms Unification.WaveMemory.quadrupolePotential_laplacian_zero
#print axioms Unification.WaveMemory.pp_wave_vacuum
#print axioms Unification.WaveMemory.pp_wave_riemann_x
#print axioms Unification.WaveMemory.pp_wave_riemann_y
#print axioms Unification.WaveMemory.pp_wave_transverse_deviation
#print axioms Unification.WaveMemory.Polarization.sign_sq
#print axioms Unification.WaveMemory.Polarization.sign_ne_zero
#print axioms Unification.WaveMemory.WavePulse.k_eq_zero_of_not_mem
#print axioms Unification.WaveMemory.WavePulse.k_eq_zero_of_nonpos
#print axioms Unification.WaveMemory.WavePulse.k_eq_zero_of_ge
#print axioms Unification.WaveMemory.WavePulse.u₁_pos_of_ne_zero
#print axioms Unification.WaveMemory.TransverseDeviation.continuous_ξ
#print axioms Unification.WaveMemory.TransverseDeviation.continuous_ξ'
#print axioms Unification.WaveMemory.velocity_sub_eq_integral
#print axioms Unification.WaveMemory.separation_sub_eq_integral
#print axioms Unification.WaveMemory.memory_written_only_during_passage
#print axioms Unification.WaveMemory.velocity_jump_eq_pulseIntegral
#print axioms Unification.WaveMemory.pulseIntegral_pos
#print axioms Unification.WaveMemory.stretching_stays_positive
#print axioms Unification.WaveMemory.memory_permanent
#print axioms Unification.WaveMemory.memory_permanent_plus
#print axioms Unification.WaveMemory.separation_at_end_eq_moment
#print axioms Unification.WaveMemory.displacement_memory
#print axioms Unification.WaveMemory.memory_is_a_record
#print axioms Unification.WaveMemory.distinct_pulses_same_record
