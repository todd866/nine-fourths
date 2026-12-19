import Unification.Geometry.StaticRicci

/-!
# The static Einstein equations for `−N² (dx⁰)² + |dx|²`: an equation for the lapse

Section AB of `docs/REGISTRATION_HEAT.md`, step 3. For a static metric `−N² dt² + h` the
time–time Einstein equation is `Δ_h N = 4πG N (ρ + tr S)` and the space–space ones are
`Ric[h]_{ij} − N⁻¹ ∇_i∇_j N = 8πG (S_{ij} − ½ h_{ij} (tr S − ρ))` (standard). This module proves
them on the rung the library's geometry supports exactly: flat `h`, any lapse `N = e^U` with
`∂₀U = 0`, any number `n` of spatial directions, any `Λ` and coupling `α` (`α = 8πG`).
Everything is computed from `Geometry.ricci` through `StaticRicci.ricci_eq`.

* `D_lapse`, `ev_DD_lapse` (THEOREMS): `∂N = N ∂U`, `∂_i∂_j N = N (∂_i∂_j U + ∂_i U ∂_j U)`.
* `ricci_00`, `ricci_0s`, `ricci_s0`, `ricci_ss` (THEOREMS): `R₀₀ = N ΔN`, `R₀ᵢ = 0`,
  `R_{ij} = −∂_i∂_j N / N`.
* `scalar_eq` (THEOREM): `R = −2 ΔN / N`.
* `einstein_iff` (THEOREM): `Ric − ½ R g + Λ g = α T` at a point exactly when
  `α T₀₀ = −Λ N²`, `T₀ᵢ = Tᵢ₀ = 0` (times `α`), and `(δ_{ij} ΔN − ∂_i∂_j N)/N + Λ δ_{ij} = α T_{ij}`.
* `energy_density_flat` (THEOREM): with flat `h`, Einstein's equation forces the energy density the
  static record reads, `ρ = T₀₀/N²`, to be `−Λ/α`. Energy density sits in the curvature of `h`.
* `lapse_equation` (THEOREM): Einstein's equation gives
  `(n − 1) ΔN = N (α ((n − 2) ρ + tr S) − 2Λ)`, the trace-reversed time–time component; for
  `n = 3`, `Λ = 0`, `α = 8πG` it is `ΔN = 4πG N (ρ + tr S)`.
* `lap_affine`, `poisson_limit` (THEOREMS): for `N = 1 + εΦ`, `ρ = ε ρ₁`, `tr S = ε² s₂`, `Λ = 0`,
  if the lapse equation holds for three values `ε, ε/2, ε/4` then
  `(n − 1) ΔΦ = α (n − 2) ρ₁`: for `n = 3`, `ΔΦ = 4πG ρ₁` (Poisson).
* `clausius_iff_static_einstein`, `clausius_lapse` (THEOREMS): D¹⁴'s Clausius ⇔ Einstein,
  read on this metric, is the system above, and Clausius on every null direction gives the lapse
  equation sourced by `ρ` and `tr S`.
* `nullDust_iff` (THEOREM): D¹⁷'s pointwise test with dust of coordinate density `m`
  (`R(k, k) = κ m (k⁰)²` on the cone) holds exactly when `∂_i∂_j N = (ΔN − κ m/N) δ_{ij}`.
  `nullDust_origin` (THEOREM): for `U = ½|x|²` it holds at the origin with `κ m = n − 1 > 0`
  (`n ≥ 2`). D¹⁷'s `no_matter` does not hold for this metric.
* `einstein_dust_flat` (THEOREM): Einstein's equation with dust at rest and flat `h` forces
  `α m = −Λ N²` everywhere, so `m = 0` when `Λ = 0`: D¹⁷'s `einstein_forces_no_matter`, now located
  in the flatness of `h`.

**Not shown here.** Curved `h`: the Hamiltonian constraint `R[h] = 2αρ + 2Λ` and `Ric[h]` in the
space–space equations need the Ricci tensor of a general static metric, which the library does
not compute; conformally flat `h` is the next rung.
-/

namespace Unification.Geometry.StaticEinstein

open Matrix
open Unification.Geometry.StaticRicci (staticOf ev_g ev_inv ricci_eq)
open Unification.Geometry.ConformallyFlat (eφ ev_eφ D_eφ)
open Unification.Geometry.ConformalFRW (δ δ_self δ_ne ev_C)

noncomputable section

variable {n : ℕ} (U : Scalar (n + 1))

/-- The lapse `N = e^U` of `staticOf U`. -/
def lapse : Scalar (n + 1) := eφ U 1

theorem ev_lapse (p : Vec (n + 1)) : ev p (lapse U) = Real.exp (ev p U) := by
  simp [lapse, ev_eφ]

theorem lapse_pos (p : Vec (n + 1)) : 0 < ev p (lapse U) := by
  rw [ev_lapse]; exact Real.exp_pos _

theorem D_lapse (i : Fin (n + 1)) : D i (lapse U) = lapse U * D i U := by
  rw [lapse, D_eφ]
  apply Subtype.ext; funext x
  change 1 * Real.exp (1 * U.val x) * (D i U).val x = Real.exp (1 * U.val x) * (D i U).val x
  ring

/-- **THEOREM**. `∂_i∂_j N = N (∂_i∂_j U + ∂_i U ∂_j U)`. -/
theorem ev_DD_lapse (p : Vec (n + 1)) (i j : Fin (n + 1)) :
    ev p (D i (D j (lapse U))) =
      ev p (lapse U) * (ev p (D i (D j U)) + ev p (D i U) * ev p (D j U)) := by
  rw [D_lapse, D_mul, D_lapse]
  simp only [map_add, map_mul]
  ring

/-- The flat spatial Laplacian at `p`. -/
def lap (f : Scalar (n + 1)) (p : Vec (n + 1)) : ℝ := ∑ i : Fin n, ev p (D i.succ (D i.succ f))

variable {U} (hU0 : D 0 U = 0)
include hU0

theorem ev_D0U (p : Vec (n + 1)) : ev p (D 0 U) = 0 := by rw [hU0, map_zero]

theorem ev_DD0U (p : Vec (n + 1)) (i : Fin (n + 1)) : ev p (D i (D 0 U)) = 0 := by
  rw [hU0, map_zero, map_zero]

theorem ev_D0DU (p : Vec (n + 1)) (i : Fin (n + 1)) : ev p (D 0 (D i U)) = 0 := by
  rw [D_comm, ev_DD0U hU0]

/-- **THEOREM**. `R₀₀ = N ΔN`. -/
theorem ricci_00 (p : Vec (n + 1)) :
    ev p (ricci (staticOf U) 0 0) = ev p (lapse U) * lap (lapse U) p := by
  rw [ricci_eq U hU0, lap]
  simp only [ev_DD_lapse, δ_self, Fin.sum_univ_succ (n := n), ev_D0U hU0, ev_DD0U hU0, ev_lapse,
    one_mul, mul_zero, zero_add, sub_zero]
  have hE : Real.exp (2 * ev p U) = Real.exp (ev p U) * Real.exp (ev p U) := by
    rw [← Real.exp_add]; ring_nf
  rw [hE, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **THEOREM**. `R₀ᵢ = 0`. -/
theorem ricci_0s (p : Vec (n + 1)) (j : Fin n) : ev p (ricci (staticOf U) 0 j.succ) = 0 := by
  rw [ricci_eq U hU0, δ_ne (Fin.succ_ne_zero j), ev_D0DU hU0, ev_D0U hU0]; ring

/-- **THEOREM**. `Rᵢ₀ = 0`. -/
theorem ricci_s0 (p : Vec (n + 1)) (i : Fin n) : ev p (ricci (staticOf U) i.succ 0) = 0 := by
  rw [ricci_eq U hU0, δ_ne (Fin.succ_ne_zero i), ev_DD0U hU0, ev_D0U hU0]; ring

/-- **THEOREM**. `R_{ij} = −∂_i∂_j N / N`. -/
theorem ricci_ss (p : Vec (n + 1)) (i j : Fin n) :
    ev p (ricci (staticOf U) i.succ j.succ) =
      -(ev p (D i.succ (D j.succ (lapse U))) / ev p (lapse U)) := by
  rw [ricci_eq U hU0, δ_ne (Fin.succ_ne_zero i), ev_DD_lapse]
  have := (lapse_pos U p).ne'
  field_simp
  ring

omit hU0 in
theorem δ_succ (i j : Fin n) : δ i.succ j.succ = δ i j := by
  simp [δ, Fin.succ_inj]

omit hU0 in
theorem sum_δ (f : Fin n → ℝ) (i : Fin n) : ∑ j, δ i j * f j = f i := by
  rw [Finset.sum_eq_single i]
  · rw [δ_self, one_mul]
  · intro j _ hj; rw [δ_ne (Ne.symm hj), zero_mul]
  · simp

omit hU0 in
theorem exp_neg_two (p : Vec (n + 1)) :
    Real.exp (-2 * ev p U) = 1 / ev p (lapse U) ^ 2 := by
  rw [ev_lapse, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]; ring_nf

omit hU0 in
theorem exp_two (p : Vec (n + 1)) : Real.exp (2 * ev p U) = ev p (lapse U) ^ 2 := by
  rw [ev_lapse, ← Real.exp_nat_mul]; ring_nf

/-- **THEOREM**. `R = −2 ΔN / N`. -/
theorem scalar_eq (p : Vec (n + 1)) :
    ev p (scalarCurvature (staticOf U)) = -2 * lap (lapse U) p / ev p (lapse U) := by
  have hN := (lapse_pos U p).ne'
  unfold scalarCurvature
  simp only [map_sum, map_add, map_mul, ev_inv, Fin.sum_univ_succ (n := n), δ_self,
    δ_ne (Fin.succ_ne_zero _), δ_ne (Fin.succ_ne_zero _).symm, δ_succ, ricci_0s hU0,
    ricci_s0 hU0, ricci_00 hU0, ricci_ss hU0, exp_neg_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, one_mul, mul_one,
    Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun i _ => sum_δ (fun j => -(ev p (D i.succ (D j.succ (lapse U))) /
    ev p (lapse U))) i]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← lap]
  field_simp
  ring

/-- The entry `(a, b)` of `Ric − ½ R g + Λ g` at `p`. -/
def einE (U : Scalar (n + 1)) (Λ : ℝ) (p : Vec (n + 1)) (a b : Fin (n + 1)) : ℝ :=
  ev p (ricci (staticOf U) a b) - 1 / 2 * ev p (scalarCurvature (staticOf U)) *
    ev p ((staticOf U).g a b) + Λ * ev p ((staticOf U).g a b)

theorem einE_00 (Λ : ℝ) (p : Vec (n + 1)) : einE U Λ p 0 0 = -Λ * ev p (lapse U) ^ 2 := by
  have hN := (lapse_pos U p).ne'
  simp only [einE, ricci_00 hU0, scalar_eq hU0, ev_g, δ_self, exp_two]
  field_simp
  ring

theorem einE_0s (Λ : ℝ) (p : Vec (n + 1)) (j : Fin n) : einE U Λ p 0 j.succ = 0 := by
  simp only [einE, ricci_0s hU0, ev_g, δ_self, δ_ne (Fin.succ_ne_zero j),
    δ_ne (Fin.succ_ne_zero j).symm]
  ring

theorem einE_s0 (Λ : ℝ) (p : Vec (n + 1)) (i : Fin n) : einE U Λ p i.succ 0 = 0 := by
  simp only [einE, ricci_s0 hU0, ev_g, δ_self, δ_ne (Fin.succ_ne_zero i)]
  ring

theorem einE_ss (Λ : ℝ) (p : Vec (n + 1)) (i j : Fin n) :
    einE U Λ p i.succ j.succ = (δ i j * lap (lapse U) p - ev p (D i.succ (D j.succ (lapse U)))) /
      ev p (lapse U) + Λ * δ i j := by
  have hN := (lapse_pos U p).ne'
  simp only [einE, ricci_ss hU0, scalar_eq hU0, ev_g, δ_ne (Fin.succ_ne_zero i), δ_succ]
  field_simp
  ring

/-- **THEOREM** (the Einstein tensor's components). At `p`, with `N = e^U`, `ΔN` and `∂_i∂_j N`
the flat spatial ones, `Ric − ½ R g + Λ g = α T` holds exactly when
`α T₀₀ = −Λ N²`, `α T₀ⱼ = 0`, `α Tᵢ₀ = 0`, and `(δ_{ij} ΔN − ∂_i∂_j N)/N + Λ δ_{ij} = α T_{ij}`. -/
theorem einstein_iff (p : Vec (n + 1)) (T : Tensor (n + 1)) (Λ α : ℝ) :
    atPoint p (ricci (staticOf U)) -
        ((1 / 2 : ℝ) * ev p (scalarCurvature (staticOf U))) • atPoint p (staticOf U).g +
          Λ • atPoint p (staticOf U).g = α • atPoint p T ↔
      α * ev p (T 0 0) = -Λ * ev p (lapse U) ^ 2 ∧
        (∀ j : Fin n, α * ev p (T 0 j.succ) = 0) ∧ (∀ i : Fin n, α * ev p (T i.succ 0) = 0) ∧
        ∀ i j : Fin n, (δ i j * lap (lapse U) p - ev p (D i.succ (D j.succ (lapse U)))) /
          ev p (lapse U) + Λ * δ i j = α * ev p (T i.succ j.succ) := by
  rw [← Matrix.ext_iff]
  have key : ∀ a b, (atPoint p (ricci (staticOf U)) -
        ((1 / 2 : ℝ) * ev p (scalarCurvature (staticOf U))) • atPoint p (staticOf U).g +
          Λ • atPoint p (staticOf U).g) a b = einE U Λ p a b := fun a b => by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, atPoint, einE]
  simp only [key, Matrix.smul_apply, smul_eq_mul, atPoint]
  constructor
  · intro h
    refine ⟨?_, fun j => ?_, fun i => ?_, fun i j => ?_⟩
    · rw [← h 0 0, einE_00 hU0]
    · rw [← h 0 j.succ, einE_0s hU0]
    · rw [← h i.succ 0, einE_s0 hU0]
    · rw [← h i.succ j.succ, einE_ss hU0]
  · rintro ⟨h00, h0s, hs0, hss⟩ a b
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · rw [einE_00 hU0, h00]
    · rw [einE_0s hU0, h0s j]
    · rw [einE_s0 hU0, hs0 i]
    · rw [einE_ss hU0, hss i j]

/-- **THEOREM** (flat link geometry holds no energy density). With flat `h`, Einstein's equation at
`p` forces `α ρ = −Λ`, `ρ = T₀₀/N²` the energy density the static record reads (`T(u, u)` for
`u = e₀/N`). -/
theorem energy_density_flat {p : Vec (n + 1)} {T : Tensor (n + 1)} {Λ α : ℝ}
    (h : atPoint p (ricci (staticOf U)) -
        ((1 / 2 : ℝ) * ev p (scalarCurvature (staticOf U))) • atPoint p (staticOf U).g +
          Λ • atPoint p (staticOf U).g = α • atPoint p T) :
    α * (ev p (T 0 0) / ev p (lapse U) ^ 2) = -Λ := by
  have h00 := ((einstein_iff hU0 p T Λ α).1 h).1
  have hN := (lapse_pos U p).ne'
  field_simp
  linarith

/-- **THEOREM** (the lapse equation). Einstein's equation at `p` gives
`(n − 1) ΔN = N (α ((n − 2) ρ + tr S) − 2Λ)`, with `ρ = T₀₀/N²` and `tr S = Σᵢ Tᵢᵢ`. This is the
trace-reversed time–time component. For `n = 3`, `Λ = 0`, `α = 8πG` it reads
`ΔN = 4πG N (ρ + tr S)`. -/
theorem lapse_equation {p : Vec (n + 1)} {T : Tensor (n + 1)} {Λ α : ℝ}
    (h : atPoint p (ricci (staticOf U)) -
        ((1 / 2 : ℝ) * ev p (scalarCurvature (staticOf U))) • atPoint p (staticOf U).g +
          Λ • atPoint p (staticOf U).g = α • atPoint p T) :
    ((n : ℝ) - 1) * lap (lapse U) p = ev p (lapse U) *
      (α * (((n : ℝ) - 2) * (ev p (T 0 0) / ev p (lapse U) ^ 2) +
        ∑ i : Fin n, ev p (T i.succ i.succ)) - 2 * Λ) := by
  obtain ⟨-, -, -, hss⟩ := (einstein_iff hU0 p T Λ α).1 h
  have hρ := energy_density_flat hU0 h
  have hN := (lapse_pos U p).ne'
  have htr : ∑ i : Fin n, ((δ i i * lap (lapse U) p - ev p (D i.succ (D i.succ (lapse U)))) /
      ev p (lapse U) + Λ * δ i i) = ∑ i : Fin n, α * ev p (T i.succ i.succ) :=
    Finset.sum_congr rfl fun i _ => hss i i
  simp only [δ_self, one_mul, mul_one, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at htr
  rw [← lap] at htr
  have hρ' : α * ev p (T 0 0) = -Λ * ev p (lapse U) ^ 2 := by
    field_simp at hρ; linarith
  field_simp at htr ⊢
  linear_combination (ev p (lapse U)) * htr - ((n : ℝ) - 2) * hρ'

end

/-! ## The Newtonian limit of the lapse equation -/

/-- The lapse equation `(n − 1) ΔN = N (α ((n − 2) ρ + tr S) − 2Λ)` on numbers. -/
def LapseEq (n : ℕ) (L N ρ trS Λ α : ℝ) : Prop :=
  ((n : ℝ) - 1) * L = N * (α * (((n : ℝ) - 2) * ρ + trS) - 2 * Λ)

/-- **THEOREM**. `Δ(1 + εΦ) = ε ΔΦ`. -/
theorem lap_affine (ε : ℝ) (Φ : Scalar (n + 1)) (p : Vec (n + 1)) :
    lap (C 1 + C ε * Φ) p = ε * lap Φ p := by
  simp only [lap, map_add, D_mul, D_const, zero_mul, zero_add, Finset.mul_sum, map_mul, ev_C]

/-- **THEOREM** (Poisson as the first-order content). Let `N = 1 + εΦ`, `ρ = ε ρ₁`,
`tr S = ε² s₂` (pressure of second order), `Λ = 0`. If the lapse equation holds for every
`0 < ε < ε₀`, then `(n − 1) ΔΦ = α (n − 2) ρ₁`; for `n = 3`, `α = 8πG`: `ΔΦ = 4πG ρ₁`. -/
theorem poisson_limit {n : ℕ} {LΦ Φ ρ₁ s₂ α ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε, 0 < ε → ε < ε₀ → LapseEq n (ε * LΦ) (1 + ε * Φ) (ε * ρ₁) (ε ^ 2 * s₂) 0 α) :
    ((n : ℝ) - 1) * LΦ = α * ((n : ℝ) - 2) * ρ₁ := by
  have red : ∀ ε, 0 < ε → ε < ε₀ →
      ((n : ℝ) - 1) * LΦ = (1 + ε * Φ) * (α * (((n : ℝ) - 2) * ρ₁ + ε * s₂)) := by
    intro ε h0 h1
    have e := h ε h0 h1
    unfold LapseEq at e
    have : ε * (((n : ℝ) - 1) * LΦ) = ε * ((1 + ε * Φ) * (α * (((n : ℝ) - 2) * ρ₁ + ε * s₂))) := by
      linear_combination e
    exact mul_left_cancel₀ h0.ne' this
  set t := ε₀ / 2
  have e1 := red t (by positivity) (by simp only [t]; linarith)
  have e2 := red (t / 2) (by positivity) (by simp only [t]; linarith)
  have e3 := red (t / 4) (by positivity) (by simp only [t]; linarith)
  linear_combination (1 / 3) * e1 - 2 * e2 + (8 / 3) * e3

end Unification.Geometry.StaticEinstein
