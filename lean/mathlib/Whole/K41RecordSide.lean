import Whole.RecordMatch

/-!
# K41 Cascade Balance and the `ω = 9 / 4` Record-Side Match

For a positive real cutoff family `K` and effective transfer rate `γ` (bracket flux
divided by shell energy in units of `ν k₀²`), the normalized K41 rate law
`γ R (K R) = R * (K R) ^ (2 / 3 : ℝ)` and viscous balance `γ R (K R) = (K R) ^ 2`
are supplied as explicit hypotheses (K41 is not a theorem of Navier–Stokes).

Solving that balance identifies the integer cutoff `⌊K R⌋₊` with `k41Cutoff 1 R`.
Combined with `k41_maximal_record_side` and uniqueness of limits, the main theorem
`k41_balance_record_side_iff` shows that the cascade-selected cutoff makes the
maximal exactly recoverable matrix side scale as `Re` (logarithmic Reynolds exponent `1`)
if and only if the real matrix-multiplication exponent is `ω = 9 / 4`.
-/

namespace Whole
open Filter Topology

/-- Solving the normalized K41 transfer rate law `γ = R * K^(2/3)` against the
viscous damping balance `γ = K^2` at a positive cutoff `K > 0` fixes `K = R^(3/4)`. -/
theorem k41_balance_cutoff_eq {R K γ : ℝ} (hK : 0 < K)
    (hrate : γ = R * K ^ (2 / 3 : ℝ)) (hbal : γ = K ^ 2) :
    K = R ^ (3 / 4 : ℝ) := by
  have h1 : K ^ (4 / 3 : ℝ) * K ^ (2 / 3 : ℝ) = R * K ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hK, show (4 / 3 : ℝ) + 2 / 3 = 2 by norm_num, Real.rpow_two,
      ← hbal, hrate]
  have hpos : 0 < K ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hK _
  have hR : K ^ (4 / 3 : ℝ) = R := mul_right_cancel₀ hpos.ne' h1
  calc
    K = K ^ (1 : ℝ) := (Real.rpow_one K).symm
    _ = K ^ ((4 / 3 : ℝ) * (3 / 4 : ℝ)) := by norm_num
    _ = (K ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_mul hK.le _ _
    _ = R ^ (3 / 4 : ℝ) := by rw [hR]

/-- Under the eventual normalized K41 rate law and viscous balance, the integer cutoff
`⌊K R⌋₊` eventually agrees with `k41Cutoff 1 R`. -/
theorem k41_balance_floor_eventually_eq (K : ℝ → ℝ) (γ : ℝ → ℝ → ℝ)
    (hbal : ∀ᶠ R in atTop, 0 < K R ∧
      γ R (K R) = R * (K R) ^ (2 / 3 : ℝ) ∧
      γ R (K R) = (K R) ^ 2) :
    ∀ᶠ R in atTop, ⌊K R⌋₊ = k41Cutoff 1 R := by
  filter_upwards [hbal] with R ⟨hK, hrate, hvisc⟩
  rw [k41_balance_cutoff_eq hK hrate hvisc, k41Cutoff, one_mul]

/-- Any real matrix-rank exponent limit `ω` is positive, since `n ≤ recordMatrixRank n`. -/
theorem recordMatrixRank_exponent_pos {ω : ℝ}
    (exponent : Tendsto (fun n : ℕ => Real.log (recordMatrixRank n) / Real.log n) atTop (𝓝 ω)) :
    0 < ω := by
  have hge : (1 : ℝ) ≤ ω := by
    apply ge_of_tendsto exponent
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hle : (n : ℝ) ≤ (recordMatrixRank n : ℝ) := by exact_mod_cast matrix_side_le_rank n
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (recordMatrixRank n : ℝ) :=
      Real.log_le_log (by linarith) hle
    exact (one_le_div hlog_pos).mpr hlog_le
  linarith

/-- Under the explicit normalized K41 rate law and viscous balance, the logarithmic
Reynolds exponent of the maximal exactly recoverable matrix side at cutoff `⌊K R⌋₊`
is `9 / (4ω)`. -/
theorem k41_balance_maximal_record_side (K : ℝ → ℝ) (γ : ℝ → ℝ → ℝ) (ω : ℝ)
    (hbal : ∀ᶠ R in atTop, 0 < K R ∧
      γ R (K R) = R * (K R) ^ (2 / 3 : ℝ) ∧
      γ R (K R) = (K R) ^ 2)
    (exponent : Tendsto (fun n : ℕ => Real.log (recordMatrixRank n) / Real.log n) atTop (𝓝 ω)) :
    Tendsto (fun R => Real.log (maximalRecordSide ⌊K R⌋₊) / Real.log R)
      atTop (𝓝 ((9 / 4 : ℝ) / ω)) := by
  have hω : 0 < ω := recordMatrixRank_exponent_pos exponent
  have hbase := k41_maximal_record_side 1 ω zero_lt_one hω exponent
  refine hbase.congr' ?_
  filter_upwards [k41_balance_floor_eventually_eq K γ hbal] with R hR
  rw [hR]

/-- The K41 rate law and viscous balance are explicit hypotheses here (K41 is not a
theorem of Navier–Stokes). Under those hypotheses and the defining real matrix-rank
limit, the cascade-selected cutoff `⌊K R⌋₊` makes the maximal exactly recoverable
matrix side scale as `Re` (logarithmic Reynolds exponent `1`) if and only if the
matrix exponent is `ω = 9 / 4`. -/
theorem k41_balance_record_side_iff (K : ℝ → ℝ) (γ : ℝ → ℝ → ℝ) (ω : ℝ)
    (hbal : ∀ᶠ R in atTop, 0 < K R ∧
      γ R (K R) = R * (K R) ^ (2 / 3 : ℝ) ∧
      γ R (K R) = (K R) ^ 2)
    (exponent : Tendsto (fun n : ℕ => Real.log (recordMatrixRank n) / Real.log n) atTop (𝓝 ω)) :
    Tendsto (fun R => Real.log (maximalRecordSide ⌊K R⌋₊) / Real.log R) atTop (𝓝 1) ↔
      ω = 9 / 4 := by
  have hω : 0 < ω := recordMatrixRank_exponent_pos exponent
  have hlim := k41_balance_maximal_record_side K γ ω hbal exponent
  constructor
  · intro h1
    have heq : (9 / 4 : ℝ) / ω = 1 := tendsto_nhds_unique hlim h1
    exact ((div_eq_one_iff_eq hω.ne').mp heq).symm
  · rintro rfl
    convert hlim using 2
    norm_num

end Whole
