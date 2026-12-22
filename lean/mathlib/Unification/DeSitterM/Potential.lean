import Mathlib

/-!
# The two tiers of the frontier de Sitter potential

G. B. De Luca, E. Silverstein and G. Torroba, "A Frontier de Sitter model in M theory" (arXiv:2612.30255, 2026; census
in `docs/DESITTER_M_CENSUS.md`). PDF page numbers below.

1. **Tier one is a perfect square (Section 1).** `FirstTier` takes the curvature scale `a` of the fibration, the flux
   density `ℓ`, the total five-plane charge `Q` and the tension energy. INPUT `bianchi`: twist times flux carries the
   whole charge, `a ℓ = Q` ((2.25)–(2.26), p. 16). INPUT `bps`: tension equals charge and enters with the planes' negative
   sign, `tension = -Q/2` ((2.4)–(2.5), p. 12). Then the curvature, tension and flux energies add to `(a - ℓ)²/4`
   (`FirstTier.energy_eq`), which is (4.15)'s first term. In the overall size `L` this is (1.1), `volume_square`.
   A tension off the BPS value by `δ` lowers the floor by at most `|δ|` (`first_tier_budget`).
2. **Exponents (Section 2).** A monomial in the seven lengths, each scaled by `ρ ^ wᵢ`, scales by `ρ` to its weighted
   degree (`monomial_scale`). With the weights of (4.18) the terms of (4.15) have degrees `-18`, `-21` and `-24` once the
   Einstein-frame factor `ρ⁻¹⁰` is included (`reference_degrees`). The Casimir winding sum of (2.42) is homogeneous in the
   winding vectors (`windingSum_smul`), and no winding over `(ℤ + 1/2)⁵` vanishes (`halfOdd_ne_zero`).
3. **Tier two: the window (Section 3).** For `x = ρ⁻³` the potential is `x⁶ (A - B x + C x²)` ((4.19), (4.22), p. 34).
   For `A, B, C > 0` a stationary point with positive second derivative and positive energy exists if and only if
   `1/4 < A C / B² < 49/192` (`window_iff`), which is (4.23). In the window some `x > 0` (the larger root `xPlus`, in
   the proof) is a local minimum of positive energy, in `x` (`window_localMin`) and in `ρ` (`rho_localMin`). The coefficients `A, B, C` are INPUT: the paper computes
   them from a winding sum and does not print them. `window_example` shows the window is inhabited.
-/

noncomputable section

namespace Unification.DeSitterM

open Filter Topology

/-! ## Section 1: tier one -/

/-- Tier one of the potential, (4.15)'s first term, with its two physical inputs. -/
structure FirstTier where
  /-- curvature scale of the circle fibration, `4F/(XY)` in (4.8) -/
  a : ℝ
  /-- magnetic flux density, `8q/(UVFZ)` in (4.8) -/
  ℓ : ℝ
  /-- total five-plane charge density -/
  Q : ℝ
  /-- tension energy density of the five-planes -/
  tension : ℝ
  /-- INPUT, (2.26): twist times flux carries the total charge. -/
  bianchi : a * ℓ = Q
  /-- INPUT, (2.4)–(2.5): tension equals charge (local supersymmetry); the planes have negative tension. -/
  bps : tension = -Q / 2

namespace FirstTier

/-- **Curvature, tension and flux energies add to a perfect square.** -/
theorem energy_eq (t : FirstTier) : t.a ^ 2 / 4 + t.tension + t.ℓ ^ 2 / 4 = (t.a - t.ℓ) ^ 2 / 4 := by
  rw [t.bps, ← t.bianchi]; ring

theorem energy_nonneg (t : FirstTier) : 0 ≤ t.a ^ 2 / 4 + t.tension + t.ℓ ^ 2 / 4 := by
  rw [energy_eq]; positivity

theorem energy_eq_zero_iff (t : FirstTier) : t.a ^ 2 / 4 + t.tension + t.ℓ ^ 2 / 4 = 0 ↔ t.a = t.ℓ := by
  rw [energy_eq, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]; norm_num

end FirstTier

/-- **Error budget of tier one.** A tension that misses the BPS value `-a ℓ / 2` by `δ` lowers the floor `(a - ℓ)²/4` by at most `|δ|`. -/
theorem first_tier_budget (a ℓ tension : ℝ) :
    (a - ℓ) ^ 2 / 4 - |tension + a * ℓ / 2| ≤ a ^ 2 / 4 + tension + ℓ ^ 2 / 4 := by
  have := neg_abs_le (tension + a * ℓ / 2)
  nlinarith

/-- **(1.1).** `A/L⁹ - 2√(AB)/L¹² + B/L¹⁵ = L⁻⁷ (√A/L - √B/L⁴)²`. -/
theorem volume_square {A B L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : L ≠ 0) :
    A / L ^ 9 - 2 * Real.sqrt (A * B) / L ^ 12 + B / L ^ 15 =
      (Real.sqrt A / L - Real.sqrt B / L ^ 4) ^ 2 / L ^ 7 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ A = a ^ 2 := ⟨√A, Real.sqrt_nonneg _, (Real.sq_sqrt hA).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ B = b ^ 2 := ⟨√B, Real.sqrt_nonneg _, (Real.sq_sqrt hB).symm⟩
  rw [Real.sqrt_sq ha, Real.sqrt_sq hb, show a ^ 2 * b ^ 2 = (a * b) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg ha hb)]
  field_simp
  ring

/-- For `A, L > 0` and `B ≥ 0`, the square vanishes exactly at `L³ = √B / √A`. -/
theorem volume_square_eq_zero_iff {A B L : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hL : 0 < L) :
    A / L ^ 9 - 2 * Real.sqrt (A * B) / L ^ 12 + B / L ^ 15 = 0 ↔ L ^ 3 = Real.sqrt B / Real.sqrt A := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  rw [volume_square hA.le hB hL.ne', div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, eq_div_iff hsA.ne']
  have h7 : L ^ 7 ≠ 0 := by positivity
  simp only [h7, or_false]
  constructor
  · intro h
    field_simp at h
    nlinarith [h]
  · intro h
    field_simp
    nlinarith [h]

/-! ## Section 2: exponents -/

/-- The weighted degree `∑ eᵢ wᵢ` of the monomial `∏ Lᵢ ^ eᵢ` when `Lᵢ` scales as `ρ ^ wᵢ`. -/
def degree {k : ℕ} (w e : Fin k → ℝ) : ℝ := ∑ i, e i * w i

/-- **A monomial in scaled lengths scales by `ρ` to its weighted degree.** -/
theorem monomial_scale {k : ℕ} (w e : Fin k → ℝ) {ρ : ℝ} (hρ : 0 < ρ) {L : Fin k → ℝ} (hL : ∀ i, 0 < L i) :
    ∏ i, (ρ ^ w i * L i) ^ e i = ρ ^ degree w e * ∏ i, L i ^ e i := by
  rw [degree, Real.rpow_sum_of_pos hρ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.mul_rpow (by positivity) (hL i).le, ← Real.rpow_mul hρ.le, mul_comm (w i)]

/-- The weights of (4.18), in the order `(X, Y, U, V, F, W, Z)`: `X, Y ∝ ρ^{5/2}`, the rest `∝ ρ`. -/
def stretch : Fin 7 → ℝ := ![5 / 2, 5 / 2, 1, 1, 1, 1, 1]

/-- Exponents of the Einstein-frame factor `e^{-σ} ∝ 1/(XYUVFWZ)`, (4.6)–(4.7). -/
def einsteinFrame : Fin 7 → ℝ := ![-1, -1, -1, -1, -1, -1, -1]
/-- `a² = 16 F²/(XY)²`. -/
def curvatureSq : Fin 7 → ℝ := ![-2, -2, 0, 0, 2, 0, 0]
/-- `ℓ_B² = 64 q²/(UVFZ)²`. -/
def fluxSq : Fin 7 → ℝ := ![0, 0, -2, -2, -2, 0, -2]
/-- `a ℓ_B = 32 q/(XYUVZ)`, the tension cross term. -/
def crossTerm : Fin 7 → ℝ := ![-1, -1, -1, -1, 0, 0, -1]
/-- The wall term `2q/(3 Z (XU)²)`. -/
def wallTerm : Fin 7 → ℝ := ![-2, 0, -2, 0, 0, 0, -1]
/-- `r₁² = (q n₁/(XVWZ))²`. -/
def flux₁Sq : Fin 7 → ℝ := ![-2, 0, 0, -2, 0, -2, -2]
/-- `r₂² = (q n₂/(YUWZ))²`. -/
def flux₂Sq : Fin 7 → ℝ := ![0, -2, -2, 0, 0, -2, -2]
/-- `r₃² = (q g_eff/(XYFZ))²`. -/
def flux₃Sq : Fin 7 → ℝ := ![-2, -2, 0, 0, -2, 0, -2]

/-- **The exponents of (4.19).** With the Einstein-frame factor, the curvature, flux, cross and wall terms scale as
`ρ⁻¹⁸`, the fluxes `r₁, r₂` and the Casimir term (degree `-11` in the five short lengths, `windingSum_smul`) as `ρ⁻²¹`,
and the flux `r₃` as `ρ⁻²⁴`. -/
theorem reference_degrees :
    degree stretch einsteinFrame = -10 ∧
    degree stretch einsteinFrame + degree stretch curvatureSq = -18 ∧
    degree stretch einsteinFrame + degree stretch fluxSq = -18 ∧
    degree stretch einsteinFrame + degree stretch crossTerm = -18 ∧
    degree stretch einsteinFrame + degree stretch wallTerm = -18 ∧
    degree stretch einsteinFrame + degree stretch flux₁Sq = -21 ∧
    degree stretch einsteinFrame + degree stretch flux₂Sq = -21 ∧
    degree stretch einsteinFrame + -11 = -21 ∧
    degree stretch einsteinFrame + degree stretch flux₃Sq = -24 := by
  simp only [degree, Fin.sum_univ_seven, stretch, einsteinFrame, curvatureSq, fluxSq, crossTerm, wallTerm,
    flux₁Sq, flux₂Sq, flux₃Sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  norm_num

/-- The Casimir winding sum `∑ⱼ ‖bⱼ‖^(-p)` of (2.42), with `p = 11` there. -/
def windingSum {ι E : Type*} [NormedAddCommGroup E] (p : ℝ) (b : ι → E) : ℝ := ∑' j, ‖b j‖ ^ (-p)

/-- **The winding sum is homogeneous.** Scaling every winding vector by `ρ > 0` scales the sum by `ρ^(-p)`. Summability
is not needed. -/
theorem windingSum_smul {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) (b : ι → E) {ρ : ℝ}
    (hρ : 0 < ρ) : windingSum p (fun j => ρ • b j) = ρ ^ (-p) * windingSum p b := by
  simp only [windingSum, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
  rw [← tsum_mul_left]
  exact tsum_congr fun j => Real.mul_rpow hρ.le (norm_nonneg _)

/-- Fermions antiperiodic around the supersymmetry-breaking translation wind a half-odd number of times, so no winding
of (2.43) vanishes along a direction of positive length. -/
theorem halfOdd_ne_zero {U : ℝ} (hU : 0 < U) (n : ℤ) : U * ((n : ℝ) + 1 / 2) ≠ 0 := by
  refine mul_ne_zero hU.ne' fun h => ?_
  have h2 : (2 * n + 1 : ℤ) = 0 := by
    have : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    exact_mod_cast this
  omega

/-! ## Section 3: tier two and the window -/

/-- The potential of (4.19) in `x = ρ⁻³`: `x⁶ (A - B x + C x²)`. -/
def threeTerm (A B C x : ℝ) : ℝ := x ^ 6 * (A - B * x + C * x ^ 2)

/-- Its derivative `x⁵ (6A - 7Bx + 8Cx²)`. -/
def dThree (A B C x : ℝ) : ℝ := x ^ 5 * (6 * A - 7 * B * x + 8 * C * x ^ 2)

/-- Its second derivative `x⁴ (30A - 42Bx + 56Cx²)`. -/
def d2Three (A B C x : ℝ) : ℝ := x ^ 4 * (30 * A - 42 * B * x + 56 * C * x ^ 2)

/-- The potential in `ρ`: `A ρ⁻¹⁸ - B ρ⁻²¹ + C ρ⁻²⁴`. -/
def potentialRho (A B C ρ : ℝ) : ℝ := A * ρ ^ (-18 : ℤ) - B * ρ ^ (-21 : ℤ) + C * ρ ^ (-24 : ℤ)

theorem threeTerm_zero (A B C : ℝ) : threeTerm A B C 0 = 0 := by simp [threeTerm]

theorem hasDerivAt_threeTerm (A B C x : ℝ) : HasDerivAt (threeTerm A B C) (dThree A B C x) x := by
  have h := (((hasDerivAt_pow 6 x).const_mul A).sub ((hasDerivAt_pow 7 x).const_mul B)).add
    ((hasDerivAt_pow 8 x).const_mul C)
  convert h using 1
  · funext y; simp only [threeTerm, Pi.add_apply, Pi.sub_apply]; ring
  · simp only [dThree]; push_cast; ring

theorem hasDerivAt_dThree (A B C x : ℝ) : HasDerivAt (dThree A B C) (d2Three A B C x) x := by
  have h := (((hasDerivAt_pow 5 x).const_mul (6 * A)).sub ((hasDerivAt_pow 6 x).const_mul (7 * B))).add
    ((hasDerivAt_pow 7 x).const_mul (8 * C))
  convert h using 1
  · funext y; simp only [dThree, Pi.add_apply, Pi.sub_apply]; ring
  · simp only [d2Three]; push_cast; ring

theorem deriv_threeTerm (A B C : ℝ) : deriv (threeTerm A B C) = dThree A B C :=
  funext fun x => (hasDerivAt_threeTerm A B C x).deriv

theorem deriv_dThree (A B C : ℝ) : deriv (dThree A B C) = d2Three A B C :=
  funext fun x => (hasDerivAt_dThree A B C x).deriv

/-- The potential in `ρ` is the potential in `x` read at `x = ρ⁻³`, for every `ρ`. -/
theorem potentialRho_eq (A B C : ℝ) : potentialRho A B C = fun ρ => threeTerm A B C (ρ ^ (-3 : ℤ)) := by
  funext ρ
  have e : ∀ (n : ℕ) (m : ℤ), (n : ℤ) * 3 = -m → (ρ ^ (-3 : ℤ)) ^ n = ρ ^ m := fun n m h => by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
  simp only [potentialRho, threeTerm]
  rw [show (ρ ^ (-3 : ℤ)) ^ 6 * (A - B * ρ ^ (-3 : ℤ) + C * (ρ ^ (-3 : ℤ)) ^ 2) =
      A * (ρ ^ (-3 : ℤ)) ^ 6 - B * (ρ ^ (-3 : ℤ)) ^ 7 + C * (ρ ^ (-3 : ℤ)) ^ 8 by ring,
    e 6 (-18) (by norm_num), e 7 (-21) (by norm_num), e 8 (-24) (by norm_num)]

/-- The larger stationary root `x₊ = (7B + √(49B² - 192AC))/(16C)` of (4.22). -/
def xPlus (A B C : ℝ) : ℝ := (7 * B + Real.sqrt (49 * B ^ 2 - 192 * A * C)) / (16 * C)

/-- **(4.23).** For `A, B, C > 0` the potential `x⁶ (A - B x + C x²)` has a stationary point with positive second
derivative and positive energy if and only if `1/4 < A C / B² < 49/192`. The lower end is the zero-energy minimum, the
upper end is where the minimum and the maximum merge. -/
theorem window_iff {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (∃ x, 0 < x ∧ dThree A B C x = 0 ∧ 0 < d2Three A B C x ∧ 0 < threeTerm A B C x) ↔
      1 / 4 < A * C / B ^ 2 ∧ A * C / B ^ 2 < 49 / 192 := by
  have hB2 : 0 < B ^ 2 := by positivity
  rw [lt_div_iff₀ hB2, div_lt_iff₀ hB2]
  constructor
  · rintro ⟨x, hx, h1, h2, h3⟩
    have g : 6 * A - 7 * B * x + 8 * C * x ^ 2 = 0 := by
      simpa [dThree, pow_ne_zero 5 hx.ne'] using h1
    have g2 : 0 < 7 * B * x - 12 * A := by
      have : 0 < 30 * A - 42 * B * x + 56 * C * x ^ 2 := by
        have := h2; simp only [d2Three] at this; exact pos_of_mul_pos_right this (by positivity)
      linarith
    have g3 : B * x < 2 * A := by
      have : 0 < A - B * x + C * x ^ 2 := by
        have := h3; simp only [threeTerm] at this; exact pos_of_mul_pos_right this (by positivity)
      linarith
    have k1 : 8 * x ^ 2 * (4 * A * C - B ^ 2) = -4 * (2 * (B * x) - 3 * A) * (B * x - 2 * A) := by
      linear_combination (4 * A) * g
    have k2 : x ^ 2 * (49 * B ^ 2 - 192 * A * C) = (7 * (B * x) - 12 * A) ^ 2 := by
      linear_combination (-24 * A) * g
    have hx2 : 0 < x ^ 2 := pow_pos hx 2
    constructor
    · have : 0 < 8 * x ^ 2 * (4 * A * C - B ^ 2) := by
        rw [k1]; have : 0 < 2 * (B * x) - 3 * A := by linarith
        have : 0 < 2 * A - B * x := by linarith
        nlinarith
      nlinarith
    · have : 0 < x ^ 2 * (49 * B ^ 2 - 192 * A * C) := by
        rw [k2]; exact pow_pos (by linarith) 2
      nlinarith
  · rintro ⟨h1, h2⟩
    set D := 49 * B ^ 2 - 192 * A * C with hD
    have hD0 : 0 < D := by linarith
    set s := Real.sqrt D with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr hD0
    have hss : s ^ 2 = D := Real.sq_sqrt hD0.le
    set x := xPlus A B C with hxdef
    have hxs : 16 * C * x = 7 * B + s := by
      rw [hxdef, xPlus, ← hD, ← hs]; field_simp
    have hx : 0 < x := by
      have : 0 < 16 * C * x := by rw [hxs]; linarith
      exact pos_of_mul_pos_right this (by linarith)
    have g : 6 * A - 7 * B * x + 8 * C * x ^ 2 = 0 := by
      have : 32 * C * (6 * A - 7 * B * x + 8 * C * x ^ 2) = 0 := by
        have e : 32 * C * (6 * A - 7 * B * x + 8 * C * x ^ 2) = (16 * C * x) ^ 2 - 14 * B * (16 * C * x) +
            192 * A * C := by ring
        rw [e, hxs]; linear_combination hss + hD
      rcases mul_eq_zero.mp this with h | h
      · exfalso; linarith
      · exact h
    have g2 : 0 < 7 * B * x - 12 * A := by
      have : 7 * B * x - 12 * A = x * (16 * C * x - 7 * B) := by linear_combination (-2) * g
      rw [this, hxs]; exact mul_pos hx (by linarith)
    have k1 : 8 * x ^ 2 * (4 * A * C - B ^ 2) = -4 * (2 * (B * x) - 3 * A) * (B * x - 2 * A) := by
      linear_combination (4 * A) * g
    have g3 : B * x < 2 * A := by
      have hpos : 0 < 8 * x ^ 2 * (4 * A * C - B ^ 2) := by
        have : 0 < x ^ 2 := pow_pos hx 2
        nlinarith
      rw [k1] at hpos
      have : 0 < 2 * (B * x) - 3 * A := by linarith
      nlinarith
    refine ⟨x, hx, ?_, ?_, ?_⟩
    · simp only [dThree, g, mul_zero]
    · have : 30 * A - 42 * B * x + 56 * C * x ^ 2 = 7 * B * x - 12 * A := by linear_combination 7 * g
      simp only [d2Three, this]; exact mul_pos (pow_pos hx 4) g2
    · have : A - B * x + C * x ^ 2 = (2 * A - B * x) / 8 := by linear_combination g / 8
      simp only [threeTerm, this]
      have : 0 < 2 * A - B * x := by linarith
      exact mul_pos (pow_pos hx 6) (by linarith)

/-- In the window, the potential has a local minimum of positive energy at some `x > 0`. -/
theorem window_localMin {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : 1 / 4 < A * C / B ^ 2) (h2 : A * C / B ^ 2 < 49 / 192) :
    ∃ x, 0 < x ∧ IsLocalMin (threeTerm A B C) x ∧ 0 < threeTerm A B C x := by
  obtain ⟨x, hx, hd, hd2, hV⟩ := (window_iff hA hB hC).mpr ⟨h1, h2⟩
  refine ⟨x, hx, isLocalMin_of_deriv_deriv_pos ?_ ?_ (hasDerivAt_threeTerm A B C x).continuousAt, hV⟩
  · rw [deriv_threeTerm, deriv_dThree]; exact hd2
  · rw [deriv_threeTerm]; exact hd

/-- **The minimum in the radial coordinate.** In the window, `A ρ⁻¹⁸ - B ρ⁻²¹ + C ρ⁻²⁴` has a local minimum of positive
energy at some `ρ > 0`. -/
theorem rho_localMin {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : 1 / 4 < A * C / B ^ 2) (h2 : A * C / B ^ 2 < 49 / 192) :
    ∃ ρ, 0 < ρ ∧ IsLocalMin (potentialRho A B C) ρ ∧ 0 < potentialRho A B C ρ := by
  obtain ⟨x, hx, hmin, hV⟩ := window_localMin hA hB hC h1 h2
  set ρ := (x⁻¹) ^ (((3 : ℕ) : ℝ)⁻¹) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (inv_pos.mpr hx) _
  have h3 : ρ ^ (3 : ℕ) = x⁻¹ := by
    rw [hρ]; exact Real.rpow_inv_natCast_pow (inv_nonneg.mpr hx.le) (by norm_num)
  have hρx : ρ ^ (-3 : ℤ) = x := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, h3, inv_inv]
  have hc : ContinuousAt (fun r : ℝ => r ^ (-3 : ℤ)) ρ := continuousAt_zpow₀ ρ (-3) (Or.inl hρ0.ne')
  rw [potentialRho_eq]
  refine ⟨ρ, hρ0, ?_, by simpa [hρx] using hV⟩
  have hmin' : IsLocalMin (threeTerm A B C) (ρ ^ (-3 : ℤ)) := by rw [hρx]; exact hmin
  exact IsLocalMin.comp_continuous (g := fun r : ℝ => r ^ (-3 : ℤ)) (b := ρ) hmin' hc

/-- The window is inhabited: `A = 1`, `B = 2`, `C = 101/100` gives `A C / B² = 101/400`. -/
theorem window_example : ∃ ρ, 0 < ρ ∧ IsLocalMin (potentialRho 1 2 (101 / 100)) ρ ∧
    0 < potentialRho 1 2 (101 / 100) ρ :=
  rho_localMin one_pos two_pos (by norm_num) (by norm_num) (by norm_num)

end Unification.DeSitterM

#print axioms Unification.DeSitterM.FirstTier.energy_eq
#print axioms Unification.DeSitterM.first_tier_budget
#print axioms Unification.DeSitterM.volume_square
#print axioms Unification.DeSitterM.volume_square_eq_zero_iff
#print axioms Unification.DeSitterM.monomial_scale
#print axioms Unification.DeSitterM.reference_degrees
#print axioms Unification.DeSitterM.windingSum_smul
#print axioms Unification.DeSitterM.halfOdd_ne_zero
#print axioms Unification.DeSitterM.window_iff
#print axioms Unification.DeSitterM.window_localMin
#print axioms Unification.DeSitterM.rho_localMin
#print axioms Unification.DeSitterM.window_example
