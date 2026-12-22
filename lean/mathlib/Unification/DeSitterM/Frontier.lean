import Unification.DeSitterM.Potential
import Unification.DeSitterM.Minimum
import Unification.Cosmology

/-!
# The frontier de Sitter numbers

The numbers that De Luca, Silverstein and Torroba (arXiv:2612.30255; census `docs/DESITTER_M_CENSUS.md`) quote for their
conclusions, checked by `norm_num`, and the conclusion of Sec. 5.1 as a theorem from them.

1. **Sec. 5.1 (Section 1).** The paper's budgets for the comparison data, p. 47: `M₁₁ ≥ 0.98 - 0.000077`,
   `M₂₂ ≥ 0.995 (0.35668 - 0.03833 - 0.00093)`, `|M₁₂| ≤ 0.000552 + 0.05071`, `j₁ ≤ 4 × 10⁻⁷ + 7.32 × 10⁻⁹`,
   `j₂ ≤ |(22.709, 5.334, 3.542)| × 10⁻⁶`. They are within the rounded values of (5.25) (`budgets`). `M⁻¹ j` is below
   `(4.44 × 10⁻⁶, 7.57 × 10⁻⁵)` (`inv_j`, (5.27)), and the box `R = (4.5 × 10⁻⁶, 7.65 × 10⁻⁵)` holds more than `1.01 M⁻¹ j` and
   lies in the tested region (`box_fits`). **`stability12`**: any energy meeting the INPUTs of `Comparison` with these
   budgets on that box, and a trial energy within `4.4 × 10⁻⁹` of `0.9993348175 - 0.9983279761` (p. 48), has a local minimum
   inside the box with energy above `10⁻³` in the paper's normalised units. `example12` meets every input with numbers
   inside those budgets, so they can all hold together (`example12_min`).
2. **Sec. 5.3–5.5 (Section 2).** Table 3 adds to at most `279` ppm, `126` below the `405` ppm tolerance (`table3`); the
   wall gap leaves `924 - 2 · 405 = 114` ppm (`wall_gap`).
3. **Scales (Section 3).** `(a - ℓ_B)²/a² ≃ 2.9 × 10⁻⁷` from `a/ℓ_B = 0.99946` (`square_remainder`). With `c = 1`,
   `Cosmology.deSitterHubble` at `Λ/M₄² = 7.02 × 10⁻³⁵` is `4.84 × 10⁻¹⁸` to the quoted digits (`hubble_ref`, (4.26)), and the
   range `4.2`–`9 × 10⁻³⁵` of (5.45) gives `3.7`–`5.5 × 10⁻¹⁸` (`hubble_range`).
-/

noncomputable section

namespace Unification.DeSitterM

open Filter Topology

/-! ## Section 1: Sec. 5.1 -/

/-- **The budgets behind (5.25) are within its rounded entries.** -/
theorem budgets :
    (0.979 : ℝ) ≤ 0.98 - 0.000077 ∧ (0.315 : ℝ) ≤ 0.995 * (0.35668 - 0.03833 - 0.00093) ∧
    (0.000552 : ℝ) + 0.05071 ≤ 0.052 ∧ (4e-7 : ℝ) + 7.32e-9 ≤ 4.10e-7 ∧
    Real.sqrt (22.709 ^ 2 + 5.334 ^ 2 + 3.542 ^ 2) * 1e-6 ≤ (2.36e-5 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have : Real.sqrt (22.709 ^ 2 + 5.334 ^ 2 + 3.542 ^ 2) ≤ 23.6 := by
    calc Real.sqrt (22.709 ^ 2 + 5.334 ^ 2 + 3.542 ^ 2) ≤ Real.sqrt (23.6 ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num)
      _ = 23.6 := Real.sqrt_sq (by norm_num)
  nlinarith

/-- **(5.27).** `M⁻¹ j < (4.44 × 10⁻⁶, 7.57 × 10⁻⁵)` for the rounded `j` and `M` of (5.25). -/
theorem inv_j :
    ((0.315 : ℝ) * 4.10e-7 + 0.052 * 2.36e-5) / (0.979 * 0.315 - 0.052 ^ 2) < 4.44e-6 ∧
    ((0.052 : ℝ) * 4.10e-7 + 0.979 * 2.36e-5) / (0.979 * 0.315 - 0.052 ^ 2) < 7.57e-5 := by
  constructor <;> norm_num

/-- The box `R = (4.5 × 10⁻⁶, 7.65 × 10⁻⁵)` holds `1.01 M⁻¹ j` and lies in the tested region `r₁ ≤ 10⁻⁴`,
`u₀ r₂ ≤ 1.05 × 10⁻⁷`, with `u₀ ≤ 0.001361` (`u₀ = √D_* X⁰/(2π) ≈ 0.0013606`, (5.21)). -/
theorem box_fits :
    (1.01 : ℝ) * 4.44e-6 ≤ 4.5e-6 ∧ (1.01 : ℝ) * 7.57e-5 ≤ 7.65e-5 ∧ (4.5e-6 : ℝ) ≤ 1e-4 ∧
    (0.001361 : ℝ) * 7.65e-5 ≤ 1.05e-7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Sec. 5.1: a positive local minimum at the stated momentum cutoff.** INPUT: an energy `c.V` on two groups of fields
meeting `Comparison` on the box `R = (4.5 × 10⁻⁶, 7.65 × 10⁻⁵)`, with forces and comparison matrix within the paper's
budgets (p. 47), and a trial energy within `4.4 × 10⁻⁹` of `0.9993348175 - 0.9983279761` (p. 48). Then `c.V` has a local
minimum strictly inside the box, with energy above `10⁻³` in the paper's normalised units. The inputs are bounds on the
relaxed energy `V_eff` (warp modes solved); the paper's budgets bound `(E_v, -E_p)` at the origin instead, and taking them
as bounds on `V_eff` is part of the INPUT (`Minimum`, Section 3). The modes the paper checks separately on p. 48 (unforced
directions) are outside this statement. -/
theorem stability12 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [ProperSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [ProperSpace E₂] (c : Comparison E₁ E₂)
    (hj₁ : c.j₁ ≤ 4e-7 + 7.32e-9) (hj₂ : c.j₂ ≤ Real.sqrt (22.709 ^ 2 + 5.334 ^ 2 + 3.542 ^ 2) * 1e-6)
    (hM₁ : 0.98 - 0.000077 ≤ c.M₁₁) (hM₂ : 0.995 * (0.35668 - 0.03833 - 0.00093) ≤ c.M₂₂)
    (hm : c.m ≤ 0.000552 + 0.05071) (hR₁ : c.R₁ = 4.5e-6) (hR₂ : c.R₂ = 7.65e-5)
    (hE : |c.E₀ - (0.9993348175 - 0.9983279761)| ≤ 4.4e-9) :
    ∃ z : E₁ × E₂, ‖z.1‖ < c.R₁ ∧ ‖z.2‖ < c.R₂ ∧ IsLocalMin c.V z ∧ 1 / 1000 < c.V z := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := budgets
  let c' := c.weaken 4.10e-7 2.36e-5 0.979 0.315 0.052 (hj₁.trans b₄) (hj₂.trans b₅) (b₁.trans hM₁)
    (b₂.trans hM₂) (hm.trans b₃)
  obtain ⟨z, h1, h2, hloc, -, hE'⟩ := c'.exists_min (by norm_num [c', Comparison.weaken])
    (by norm_num [c', Comparison.weaken]) (by norm_num [c', Comparison.weaken, hR₁, hR₂])
    (by norm_num [c', Comparison.weaken, hR₁, hR₂])
  refine ⟨z, h1, h2, hloc, ?_⟩
  have hs : c'.shift < 8.94e-10 := by norm_num [c', Comparison.weaken, Comparison.shift]
  have hE0 := (abs_le.mp hE).1
  change c.E₀ - c'.shift ≤ c.V z at hE'
  linarith

/-- An explicit energy `E₀ - j·x + ½ xᵀ M x` on `ℝ × ℝ`, with forces and matrix inside the budgets of p. 47:
`j = (4.07 × 10⁻⁷, 2.35 × 10⁻⁵)`, `M₁₁ = 0.98`, `M₂₂ = 0.316`, `m = 0.05`. -/
def example12 : Comparison ℝ ℝ where
  V z := (0.9993348175 - 0.9983279761) - 4.07e-7 * z.1 - 2.35e-5 * z.2 +
    (0.98 * z.1 ^ 2 - 2 * 0.05 * z.1 * z.2 + 0.316 * z.2 ^ 2) / 2
  E₀ := 0.9993348175 - 0.9983279761
  j₁ := 4.07e-7
  j₂ := 2.35e-5
  M₁₁ := 0.98
  M₂₂ := 0.316
  m := 0.05
  R₁ := 4.5e-6
  R₂ := 7.65e-5
  m_nonneg := by norm_num
  R₁_pos := by norm_num
  R₂_pos := by norm_num
  cont := Continuous.continuousOn (by fun_prop)
  lower z _ := by
    simp only [Real.norm_eq_abs]
    have h1 := le_abs_self z.1
    have h2 := le_abs_self z.2
    have h3 : z.1 * z.2 ≤ |z.1| * |z.2| := by rw [← abs_mul]; exact le_abs_self _
    have h4 := sq_abs z.1
    have h5 := sq_abs z.2
    nlinarith
  face₁ z _ h := by
    refine ⟨-4.07e-7 * z.1 - 0.05 * z.1 * z.2 + 0.98 * z.1 ^ 2, ?_, ?_⟩
    · have := ((hasDerivAt_id (1 : ℝ)).const_mul (-4.07e-7 * z.1 - 0.05 * z.1 * z.2)).const_add
        ((0.9993348175 - 0.9983279761) - 2.35e-5 * z.2 + 0.316 * z.2 ^ 2 / 2) |>.add
        ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (0.98 * z.1 ^ 2 / 2))
      convert this using 1
      · funext t; simp only [smul_eq_mul, Pi.add_apply, id]; ring
      · norm_num
    · simp only [Real.norm_eq_abs] at h ⊢
      have h1 := le_abs_self z.1
      have h3 : z.1 * z.2 ≤ |z.1| * |z.2| := by rw [← abs_mul]; exact le_abs_self _
      have h4 := sq_abs z.1
      rw [h] at h1 h3 h4
      nlinarith
  face₂ z _ h := by
    refine ⟨-2.35e-5 * z.2 - 0.05 * z.1 * z.2 + 0.316 * z.2 ^ 2, ?_, ?_⟩
    · have := ((hasDerivAt_id (1 : ℝ)).const_mul (-2.35e-5 * z.2 - 0.05 * z.1 * z.2)).const_add
        ((0.9993348175 - 0.9983279761) - 4.07e-7 * z.1 + 0.98 * z.1 ^ 2 / 2) |>.add
        ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (0.316 * z.2 ^ 2 / 2))
      convert this using 1
      · funext t; simp only [smul_eq_mul, Pi.add_apply, id]; ring
      · norm_num
    · simp only [Real.norm_eq_abs] at h ⊢
      have h2 := le_abs_self z.2
      have h3 : z.1 * z.2 ≤ |z.1| * |z.2| := by rw [← abs_mul]; exact le_abs_self _
      have h5 := sq_abs z.2
      rw [h] at h2 h3 h5
      nlinarith

/-- **The inputs of `stability12` hold together.** -/
theorem example12_min : ∃ z : ℝ × ℝ, ‖z.1‖ < example12.R₁ ∧ ‖z.2‖ < example12.R₂ ∧ IsLocalMin example12.V z ∧
    1 / 1000 < example12.V z := by
  have hs : (23.5 : ℝ) ≤ Real.sqrt (22.709 ^ 2 + 5.334 ^ 2 + 3.542 ^ 2) := by
    rw [show (23.5 : ℝ) = Real.sqrt (23.5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine stability12 example12 (by norm_num [example12]) ?_ (by norm_num [example12]) (by norm_num [example12])
    (by norm_num [example12]) rfl rfl (by norm_num [example12])
  show (2.35e-5 : ℝ) ≤ _
  nlinarith

/-! ## Section 2: Sec. 5.3–5.5 -/

/-- **Table 3 and (5.44).** The entries add to at most `279` ppm, `126` ppm below the tolerance of `405`. -/
theorem table3 :
    (0.30 : ℝ) + (25 + 4) + (90 + 23) + (69 + 11 + 1) + 19.76 + 27 + 7 + 1.50 ≤ 279 ∧ (405 : ℝ) - 279 = 126 := by
  constructor <;> norm_num

/-- **The wall gap, p. 52.** Opposite corrections of `405` ppm each leave the `924` ppm gap `114` ppm. -/
theorem wall_gap : (924 : ℝ) - 2 * 405 = 114 ∧ (0 : ℝ) < 924 - 2 * 405 := by
  constructor <;> norm_num

/-! ## Section 3: scales -/

/-- **p. 35.** `a/ℓ_B = 0.99946` leaves `(a - ℓ_B)²/a² = (1 - ℓ_B/a)²` between `2.8` and `3.0 × 10⁻⁷`. -/
theorem square_remainder : 2.8e-7 < (1 - 1 / (0.99946 : ℝ)) ^ 2 ∧ (1 - 1 / (0.99946 : ℝ)) ^ 2 < 3.0e-7 := by
  constructor <;> norm_num

/-- **(4.26).** With `c = 1` and `Λ/M₄² = 7.02 × 10⁻³⁵`, the de Sitter rate `H = √(Λ/3)` lies in
`(4.83, 4.85) × 10⁻¹⁸`. -/
theorem hubble_ref : 4.83e-18 < Cosmology.deSitterHubble BlackHole.naturalUnits 7.02e-35 ∧
    Cosmology.deSitterHubble BlackHole.naturalUnits 7.02e-35 < 4.85e-18 := by
  have hc : BlackHole.naturalUnits.c = 1 := rfl
  simp only [Cosmology.deSitterHubble, hc, one_mul]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **(5.45).** Over `4.2 × 10⁻³⁵ ≤ Λ/M₄² ≤ 9 × 10⁻³⁵` the rate lies in `(3.7, 5.5) × 10⁻¹⁸`. -/
theorem hubble_range {Λ : ℝ} (h₁ : 4.2e-35 ≤ Λ) (h₂ : Λ ≤ 9e-35) :
    3.7e-18 < Cosmology.deSitterHubble BlackHole.naturalUnits Λ ∧
      Cosmology.deSitterHubble BlackHole.naturalUnits Λ < 5.5e-18 := by
  have hc : BlackHole.naturalUnits.c = 1 := rfl
  simp only [Cosmology.deSitterHubble, hc, one_mul]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; linarith

end Unification.DeSitterM

#print axioms Unification.DeSitterM.budgets
#print axioms Unification.DeSitterM.inv_j
#print axioms Unification.DeSitterM.box_fits
#print axioms Unification.DeSitterM.stability12
#print axioms Unification.DeSitterM.example12
#print axioms Unification.DeSitterM.example12_min
#print axioms Unification.DeSitterM.table3
#print axioms Unification.DeSitterM.wall_gap
#print axioms Unification.DeSitterM.square_remainder
#print axioms Unification.DeSitterM.hubble_ref
#print axioms Unification.DeSitterM.hubble_range
