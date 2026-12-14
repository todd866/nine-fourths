import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Upper-edge probabilities for sums of independent uniform-phase cosines

For `n` independent uniform phases on `[-π, π]`, `edge n ε` is the probability that the
sum of their cosines lies in `(n - ε, n]`. The sum attains its maximum on the phase box
exactly when all phases are zero.

For `0 < n` and `0 < ε ≤ 1`, comparison with cube volumes gives
`lowerConst n * ε^(n/2) ≤ edge n ε ≤ upperConst n * ε^(n/2)`.
The upper bound holds for every `n` and `ε ≥ 0`.

The ratio `edge n ε / ε` measures average probability mass per unit width at the upper
endpoint. For one uniform phase the ratio tends to infinity as `ε → 0⁺`, consistent with the
inverse-square-root singularity of the arcsine density at this one-dimensional nondegenerate
fold. For two phases, `1/π² ≤ edge 2 ε / ε ≤ 1/2` for every `0 < ε ≤ 1`. For each fixed
`n ≥ 3` the ratio tends to zero as `ε → 0⁺`.
-/

namespace Unification.ShadowFold

open MeasureTheory Filter Topology Set Real

noncomputable section

/-- **DEFINITION**. The phase box `[-π, π]ⁿ`. -/
def box (n : ℕ) : Set (Fin n → ℝ) := Icc (fun _ => -π) (fun _ => π)

/-- **DEFINITION**. The normalised product measure `μ_n` of `n` independent uniform phases. -/
def phaseMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  (ENNReal.ofReal (2 * π) ^ n)⁻¹ • volume.restrict (box n)

/-- **DEFINITION**. The one-number reading `S_n(θ) = ∑ᵢ cos θᵢ`. -/
def reading (n : ℕ) (θ : Fin n → ℝ) : ℝ := ∑ i, Real.cos (θ i)

/-- **DEFINITION**. The edge share `μ_n {θ : S_n θ > n - ε}`. -/
def edge (n : ℕ) (ε : ℝ) : ℝ := (phaseMeasure n {θ | (n : ℝ) - ε < reading n θ}).toReal

/-- **DEFINITION**. The lower constant `c_n = (√(2/n) / π)ⁿ`. -/
def lowerConst (n : ℕ) : ℝ := (√(2 / n) / π) ^ n

/-- **DEFINITION**. The upper constant `C_n = (1/√2)ⁿ`. -/
def upperConst (n : ℕ) : ℝ := (1 / √2) ^ n

/-- The phase box is measurable. -/
theorem measurableSet_box (n : ℕ) : MeasurableSet (box n) := measurableSet_Icc

/-- **THEOREM**. The phase box has volume `(2π)ⁿ`. -/
theorem volume_box (n : ℕ) : volume (box n) = ENNReal.ofReal (2 * π) ^ n := by
  rw [box, Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_neg_eq_add, ← two_mul]

/-- The phase measure has total mass one. -/
theorem phaseMeasure_univ (n : ℕ) : phaseMeasure n univ = 1 := by
  rw [phaseMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    volume_box, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

instance (n : ℕ) : IsProbabilityMeasure (phaseMeasure n) := ⟨phaseMeasure_univ n⟩

/-- **THEOREM**. The reading never exceeds the number of clocks. -/
theorem reading_le (n : ℕ) (θ : Fin n → ℝ) : reading n θ ≤ n := by
  unfold reading
  calc ∑ i, Real.cos (θ i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Real.cos_le_one _
    _ = n := by simp

/-- **THEOREM**. On the phase box the reading reaches `n` only at `θ = 0`. -/
theorem reading_eq_iff {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ box n) :
    reading n θ = n ↔ θ = 0 := by
  constructor
  · intro h
    have hsum : ∑ i, (1 - Real.cos (θ i)) = 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← reading, h, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.2 (Real.cos_le_one (θ i)))).1 hsum
    funext i
    rw [box, mem_Icc] at hθ
    have habs : |θ i| ≤ π := abs_le.2 ⟨hθ.1 i, hθ.2 i⟩
    have h1 := Real.cos_le_one_sub_mul_cos_sq habs
    have h2 := hzero i (Finset.mem_univ i)
    have hπ : 0 < 2 / π ^ 2 := by positivity
    have h3 : 2 / π ^ 2 * θ i ^ 2 ≤ 0 := by linarith
    have h4 : θ i ^ 2 ≤ 0 :=
      le_of_mul_le_mul_left (by rw [mul_zero]; exact h3) hπ
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h4 (sq_nonneg _))
  · rintro rfl
    simp [reading]

/-- **THEOREM**. The edge share as a box volume divided by `(2π)ⁿ`. -/
theorem edge_eq (n : ℕ) (ε : ℝ) :
    edge n ε = (volume ({θ | (n : ℝ) - ε < reading n θ} ∩ box n)).toReal / (2 * π) ^ n := by
  rw [edge, phaseMeasure, smul_apply, Measure.restrict_apply' (measurableSet_box n),
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), div_eq_inv_mul]

/-- The edge share is nonnegative. -/
theorem edge_nonneg (n : ℕ) (ε : ℝ) : 0 ≤ edge n ε := ENNReal.toReal_nonneg

/-- For `ε ≥ 0`, if `θ` lies in the phase box `[-π, π]ⁿ` and `reading n θ > n - ε`,
then every coordinate satisfies `|θᵢ| ≤ (π/√2) √ε`. -/
theorem edge_subset_cube (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    {θ | (n : ℝ) - ε < reading n θ} ∩ box n ⊆
      Icc (fun _ => -(π / √2 * √ε)) (fun _ => π / √2 * √ε) := by
  rintro θ ⟨hθ, hbox⟩
  have hθ' : (n : ℝ) - ε < reading n θ := hθ
  rw [box, mem_Icc] at hbox
  have hsum : ∑ j, (1 - Real.cos (θ j)) < ε := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← reading]
    linarith
  have key : ∀ i, |θ i| ≤ π / √2 * √ε := by
    intro i
    have hterm : 1 - Real.cos (θ i) < ε :=
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ => sub_nonneg.2 (Real.cos_le_one (θ j)))
        (Finset.mem_univ i)) hsum
    have habs : |θ i| ≤ π := abs_le.2 ⟨hbox.1 i, hbox.2 i⟩
    have h1 := Real.cos_le_one_sub_mul_cos_sq habs
    have hπ : 0 < π ^ 2 := by positivity
    have h3 : 2 / π ^ 2 * θ i ^ 2 ≤ ε := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hπ.le
    have h5 : 2 / π ^ 2 * θ i ^ 2 * π ^ 2 = 2 * θ i ^ 2 := by field_simp
    rw [h5] at h4
    have hsq : θ i ^ 2 ≤ (π / √2 * √ε) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hε]
      linarith
    calc |θ i| = √(θ i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((π / √2 * √ε) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = π / √2 * √ε := Real.sqrt_sq (by positivity)
  exact ⟨fun i => (abs_le.1 (key i)).1, fun i => (abs_le.1 (key i)).2⟩

/-- **THEOREM**. For `0 < n` and `0 < ε ≤ 1`, every phase with `|θᵢ| < √(2/n) √ε` lies in the
box and within `ε` of the maximum. -/
theorem cube_subset_edge {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (univ.pi fun _ : Fin n => Ioo (-(√(2 / n) * √ε)) (√(2 / n) * √ε)) ⊆
      {θ | (n : ℝ) - ε < reading n θ} ∩ box n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a := √(2 / n) * √ε with ha
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ^ 2 = 2 / n * ε := by
    rw [ha, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hε.le]
  have haπ : a ≤ π := by
    have h1 : 2 / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn']
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : a ^ 2 ≤ π ^ 2 := by
      rw [ha2]
      have := Real.two_le_pi
      have h3 : 2 / (n : ℝ) * ε ≤ 2 := by
        calc 2 / (n : ℝ) * ε ≤ 2 * 1 :=
              mul_le_mul h1 hε1 hε.le (by norm_num)
          _ = 2 := by ring
      nlinarith
    nlinarith [Real.pi_pos]
  intro θ hθ
  rw [mem_univ_pi] at hθ
  refine ⟨?_, ?_⟩
  · show (n : ℝ) - ε < reading n θ
    have hsq : ∀ i, θ i ^ 2 < a ^ 2 := fun i => by
      have h := hθ i
      rw [mem_Ioo] at h
      nlinarith [mul_pos (sub_pos.2 h.2) (by linarith [h.1] : 0 < θ i + a)]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hlt : ∑ i, θ i ^ 2 / 2 < ∑ _i : Fin n, a ^ 2 / 2 :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => by linarith [hsq i]
    have hcos : ∑ i, (1 - θ i ^ 2 / 2) ≤ reading n θ :=
      Finset.sum_le_sum fun i _ => Real.one_sub_sq_div_two_le_cos
    rw [Finset.sum_sub_distrib] at hcos
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcos hlt
    rw [ha2] at hlt
    have : (n : ℝ) * (2 / n * ε / 2) = ε := by field_simp
    linarith
  · rw [box, mem_Icc]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h := hθ i
      rw [mem_Ioo] at h
      show -π ≤ θ i
      linarith [h.1]
    · have h := hθ i
      rw [mem_Ioo] at h
      show θ i ≤ π
      linarith [h.2]

/-- **THEOREM**. Upper bound in square-root form: `edge n ε ≤ C_n (√ε)ⁿ` for every `ε ≥ 0`. -/
theorem edge_le_sqrt (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : edge n ε ≤ upperConst n * √ε ^ n := by
  rw [edge_eq]
  set b := π / √2 * √ε with hb
  have hb0 : 0 ≤ b := by positivity
  have hvol : volume (Icc (fun _ : Fin n => -b) (fun _ => b)) = ENNReal.ofReal (2 * b) ^ n := by
    rw [Real.volume_Icc_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_neg_eq_add, ← two_mul]
  have hle := measure_mono (μ := volume) (edge_subset_cube n hε)
  rw [hvol] at hle
  have h1 := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hle
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h1
  calc _ ≤ (2 * b) ^ n / (2 * π) ^ n := div_le_div_of_nonneg_right h1 (by positivity)
    _ = upperConst n * √ε ^ n := by
      rw [upperConst, ← div_pow, ← mul_pow]
      congr 1
      rw [hb]
      field_simp

/-- **THEOREM**. Lower bound in square-root form: `c_n (√ε)ⁿ ≤ edge n ε` for `0 < n`,
`0 < ε ≤ 1`. -/
theorem sqrt_le_edge {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    lowerConst n * √ε ^ n ≤ edge n ε := by
  rw [edge_eq]
  have hle := measure_mono (μ := volume) (cube_subset_edge hn hε hε1)
  set a := √(2 / n) * √ε with ha
  have ha0 : 0 ≤ a := by positivity
  have hvol : volume (univ.pi fun _ : Fin n => Ioo (-a) a) = ENNReal.ofReal (2 * a) ^ n := by
    rw [Real.volume_pi_Ioo]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_neg_eq_add, ← two_mul]
  rw [hvol] at hle
  have hfin : volume ({θ | (n : ℝ) - ε < reading n θ} ∩ box n) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_box]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have h1 := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h1
  calc lowerConst n * √ε ^ n = (2 * a) ^ n / (2 * π) ^ n := by
        rw [lowerConst, ← mul_pow, ← div_pow]
        congr 1
        rw [ha]
        field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h1 (by positivity)

/-- **THEOREM**. `(√ε)ⁿ = ε^{n/2}` for `ε ≥ 0`. -/
theorem sqrt_pow_eq_rpow {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : √ε ^ n = ε ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε]
  congr 1
  ring

/-- **THEOREM**. The lower constant is positive for `0 < n`. -/
theorem lowerConst_pos {n : ℕ} (hn : 0 < n) : 0 < lowerConst n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact pow_pos (div_pos (Real.sqrt_pos.2 (div_pos two_pos hn')) Real.pi_pos) n

/-- **THEOREM**. The upper constant is positive. -/
theorem upperConst_pos (n : ℕ) : 0 < upperConst n := by
  unfold upperConst
  positivity

/-- **THEOREM**. Every number of clocks: `edge n ε ≤ C_n ε^{n/2}` for all `ε ≥ 0`. -/
theorem edge_le (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    edge n ε ≤ upperConst n * ε ^ ((n : ℝ) / 2) := by
  rw [← sqrt_pow_eq_rpow hε]
  exact edge_le_sqrt n hε

/-- **THEOREM** (two-sided edge). For `0 < n` and `0 < ε ≤ 1`,
`c_n ε^{n/2} ≤ edge n ε ≤ C_n ε^{n/2}` with `c_n = (√(2/n)/π)ⁿ > 0` and
`C_n = (1/√2)ⁿ > 0`. -/
theorem edge_two_sided {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < lowerConst n ∧ 0 < upperConst n ∧
      lowerConst n * ε ^ ((n : ℝ) / 2) ≤ edge n ε ∧
      edge n ε ≤ upperConst n * ε ^ ((n : ℝ) / 2) := by
  rw [← sqrt_pow_eq_rpow hε.le]
  exact ⟨lowerConst_pos hn, upperConst_pos n, sqrt_le_edge hn hε hε1, edge_le_sqrt n hε.le⟩

/-- For one phase, `edge 1 ε / ε → ∞` as `ε → 0⁺`. -/
theorem edge_one_div_tendsto_atTop : Tendsto (fun ε => edge 1 ε / ε) (𝓝[>] 0) atTop := by
  have hc : 0 < lowerConst 1 := lowerConst_pos one_pos
  have hsqrt : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ε hε using Real.sqrt_pos.2 hε
  have hlow : Tendsto (fun ε : ℝ => lowerConst 1 * (√ε)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsqrt).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
  have h := sqrt_le_edge one_pos hε.1 hε.2.le
  rw [pow_one] at h
  calc lowerConst 1 * (√ε)⁻¹ = lowerConst 1 * √ε / ε := by
        rw [mul_div_assoc, Real.sqrt_div_self', one_div]
    _ ≤ edge 1 ε / ε := div_le_div_of_nonneg_right h hε.1.le

/-- **THEOREM** (two clocks, uniform form). For `0 < ε ≤ 1`,
`1/π² ≤ edge 2 ε / ε ≤ 1/2`. -/
theorem edge_two_div_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 / π ^ 2 ≤ edge 2 ε / ε ∧ edge 2 ε / ε ≤ 1 / 2 := by
  have hl : lowerConst 2 = 1 / π ^ 2 := by
    rw [lowerConst]
    norm_num [div_pow]
  have hu : upperConst 2 = 1 / 2 := by
    rw [upperConst, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hlo := sqrt_le_edge (by norm_num : 0 < 2) hε hε1
  have hup := edge_le_sqrt 2 hε.le
  rw [hl, h2] at hlo
  rw [hu, h2] at hup
  exact ⟨(le_div_iff₀ hε).2 hlo, (div_le_iff₀ hε).2 hup⟩

/-- As `ε → 0⁺`, `edge 2 ε / ε` stays between the
positive constants `1/π²` and `1/2`. -/
theorem edge_two_div_eventually_bounded :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 / π ^ 2 ≤ edge 2 ε / ε ∧ edge 2 ε / ε ≤ 1 / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
  exact edge_two_div_bounds hε.1 hε.2.le

/-- For each fixed `n ≥ 3`, `edge n ε / ε → 0` as
`ε → 0⁺`. -/
theorem edge_div_tendsto_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun ε => edge n ε / ε) (𝓝[>] 0) (𝓝 0) := by
  have hup : Tendsto (fun ε : ℝ => upperConst n * √ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (upperConst n)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_nonneg (edge_nonneg n ε) (le_of_lt hε)
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
    have h0 : 0 ≤ √ε := Real.sqrt_nonneg ε
    have h1 : √ε ≤ 1 := Real.sqrt_le_one.2 hε.2.le
    have h2 : √ε ^ 2 = ε := Real.sq_sqrt hε.1.le
    have hsplit : √ε ^ n = √ε ^ (n - 2) * ε := by
      calc √ε ^ n = √ε ^ (n - 2) * √ε ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
        _ = √ε ^ (n - 2) * ε := by rw [h2]
    have hpow : √ε ^ (n - 2) ≤ √ε := by
      calc √ε ^ (n - 2) ≤ √ε ^ 1 := pow_le_pow_of_le_one h0 h1 (by omega)
        _ = √ε := pow_one _
    rw [div_le_iff₀ hε.1]
    calc edge n ε ≤ upperConst n * √ε ^ n := edge_le_sqrt n hε.1.le
      _ = upperConst n * √ε ^ (n - 2) * ε := by rw [hsplit, mul_assoc]
      _ ≤ upperConst n * √ε * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (upperConst_pos n).le)
          hε.1.le

@[deprecated edge_one_div_tendsto_atTop (since := "2026-12-11")]
alias fold_one_clock := edge_one_div_tendsto_atTop

/-- Compatibility form retaining the explicit positivity of the lower bound. -/
@[deprecated edge_two_div_eventually_bounded +typeChanged (since := "2026-12-11")]
theorem fold_two_clocks :
    0 < 1 / π ^ 2 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 / π ^ 2 ≤ edge 2 ε / ε ∧ edge 2 ε / ε ≤ 1 / 2 :=
  ⟨by positivity, edge_two_div_eventually_bounded⟩

@[deprecated edge_div_tendsto_zero_of_three_le (since := "2026-12-11")]
alias fold_dissolves := edge_div_tendsto_zero_of_three_le

end

end Unification.ShadowFold

#print axioms Unification.ShadowFold.edge_two_sided
#print axioms Unification.ShadowFold.edge_le
#print axioms Unification.ShadowFold.edge_one_div_tendsto_atTop
#print axioms Unification.ShadowFold.edge_two_div_eventually_bounded
#print axioms Unification.ShadowFold.edge_div_tendsto_zero_of_three_le
#print axioms Unification.ShadowFold.reading_eq_iff
#print axioms Unification.ShadowFold.phaseMeasure_univ

/-!
## REPORT

**THEOREM** `edge_two_sided`. For `0 < n` and `0 < ε ≤ 1`,
`c_n ε^{n/2} ≤ edge n ε ≤ C_n ε^{n/2}` with `c_n = (√(2/n)/π)ⁿ` and `C_n = (1/√2)ⁿ`, both
positive. The upper half, `edge_le`, holds for every `n` (including `n = 0`) and every `ε ≥ 0`.

**THEOREM** `edge_one_div_tendsto_atTop`. For `0 < ε ≤ 1`, `edge 1 ε ≥ c_1 √ε`,
so `edge 1 ε / ε → ∞` as `ε → 0⁺`.

**THEOREM** `edge_two_div_eventually_bounded`. Eventually as `ε → 0⁺`, `1/π² ≤ edge 2 ε / ε ≤ 1/2`.
`edge_two_div_bounds` gives the same bounds for every `ε ∈ (0, 1]`.

**THEOREM** `edge_div_tendsto_zero_of_three_le`. For `n ≥ 3`, `edge n ε / ε → 0` as `ε → 0⁺`, from
`edge n ε / ε ≤ C_n √ε` on `(0, 1]`.

**THEOREM** `reading_le`, `reading_eq_iff`. `S_n ≤ n`, and on the phase box `S_n θ = n` only at
`θ = 0`. `phaseMeasure_univ` shows `μ_n` is a probability measure.

Proof details.

* For `n > 0` and `0 < ε ≤ 1`, the inner cube `|θᵢ| < √(2ε/n)` lies in the phase box
  and gives `∑ θᵢ²/2 < ε`. Conversely, within the phase box, each `1 - cos θᵢ` is at most
  `n - S_n`, so `n - S_n < ε` implies `|θᵢ| ≤ π √(ε/2)`.
  Cube volumes are products of interval lengths (`Real.volume_pi_Ioo`,
  `Real.volume_Icc_pi`), so `EuclideanSpace.volume_ball` and its Gamma-function constant are not
  needed. The exponent `n/2` is the same, and the bounds give explicit constants.
* The lower bound assumes `0 < n`. For `n = 0` the edge share is `1` for every `ε > 0`.
* The cosine bounds are Mathlib's `Real.one_sub_sq_div_two_le_cos` and
  `Real.cos_le_one_sub_mul_cos_sq`.
-/
