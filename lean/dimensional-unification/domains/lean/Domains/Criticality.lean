import Chapters.S9_LivingIngress

/-!
# Domain Bridge: Criticality, Sloppy Models, and Thermodynamic Uncertainty

Formalizes three mathematical mechanisms governing translation layers near critical points where
microscopic interior parameters are intrinsically hard to resolve from low-dimensional crust data:

1. **Sloppy-model Fisher eigenvalue compression (`sloppy_fim_eigenvalue_compression`):**
   along a geometric Fisher Information Matrix spectrum `λ j = λ₀ * r^j` (`0 < r < 1`, Machta,
   Chachra, Transtrum & Sethna 2013), sensitivity decays strictly and falls below any positive
   crust measurement resolution `ε > 0` past a finite stiff-mode cutoff `j_c` — leaving a tail of
   formally indistinguishable interior modes.
2. **Thermodynamic Uncertainty Relation (`tur_precision_requires_dissipation`):**
   from the steady-state TUR bound `2 k_B ≤ (varJ / J^2) * σ` (Barato & Seifert 2015), any
   finite-precision low-dimensional current or clock requires strictly positive entropy production
   `σ > 0`, bounded below quadratically by `2 k_B J^2 / varJ`.
3. **2D Ising critical correlation divergence (`critical_correlation_divergence`):**
   for reduced temperature `δ = |T - T_c| / T_c > 0` and exponent `ν = 1` (exact for 2D Ising
   plasma-membrane criticality, Veatch et al. 2008 / Machta et al. 2011), correlation length
   `ξ₀ / δ` grows strictly as `δ → 0+` and exceeds every finite scale `L`.
-/

namespace Domains.Criticality

private theorem pow_lt_pow_of_lt_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {j₁ j₂ : ℕ} (hlt : j₁ < j₂) : r ^ j₂ < r ^ j₁ := by
  have hstep : ∀ d : ℕ, 0 < d → r ^ (j₁ + d) < r ^ j₁ := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        rw [zero_add, pow_succ]
        exact mul_lt_of_lt_one_right (pow_pos hr0 j₁) hr1
      · have hprev := ih (Nat.pos_of_ne_zero hd0)
        rw [← Nat.add_assoc, pow_succ]
        exact lt_trans (mul_lt_of_lt_one_right (pow_pos hr0 (j₁ + d)) hr1) hprev
  rw [← Nat.add_sub_cancel' hlt.le]
  exact hstep (j₂ - j₁) (Nat.sub_pos_of_lt hlt)

/-- **Sloppy-model Fisher eigenvalue compression (Machta et al. 2013):**
for a geometrically decaying Fisher spectrum `λ₀ * r^j` (`λ₀ > 0`, `0 < r < 1`), sensitivity decays
strictly with mode index and drops permanently below any positive measurement resolution `ε > 0`
past a finite stiff-mode cutoff `j_c`. -/
theorem sloppy_fim_eigenvalue_compression
    {lam0 r : ℝ} (hlam : 0 < lam0) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ j₁ j₂ : ℕ, j₁ < j₂ → lam0 * r ^ j₂ < lam0 * r ^ j₁) ∧
    (∀ ε : ℝ, 0 < ε → ∃ j_c : ℕ, ∀ j : ℕ, j_c ≤ j → lam0 * r ^ j < ε) := by
  refine ⟨fun j₁ j₂ hlt => mul_lt_mul_of_pos_left (pow_lt_pow_of_lt_pos hr0 hr1 hlt) hlam, ?_⟩
  intro ε hε
  obtain ⟨j_c, hjc⟩ := exists_pow_lt_of_lt_one (div_pos hε hlam) hr1
  refine ⟨j_c, fun j hj => ?_⟩
  have hle : r ^ j ≤ r ^ j_c := pow_le_pow_of_le_one hr0.le hr1.le hj
  have hlt : r ^ j < ε / lam0 := lt_of_le_of_lt hle hjc
  have hmul : r ^ j * lam0 < ε := (lt_div_iff₀ hlam).mp hlt
  linarith

/-- **Thermodynamic Uncertainty Relation (Barato & Seifert 2015):**
any steady-state current/clock obeying `2 k_B ≤ (varJ / J^2) * σ` (`k_B > 0`, `J > 0`, `varJ > 0`)
requires strictly positive entropy production `σ > 0`, bounded below by `2 k_B J^2 / varJ`, and
tightening variance strictly raises that dissipation floor. -/
theorem tur_precision_requires_dissipation
    {kB J varJ σ : ℝ} (hkB : 0 < kB) (hJ : 0 < J) (hvar : 0 < varJ)
    (hTUR : 2 * kB ≤ (varJ / J ^ 2) * σ) :
    0 < σ ∧
    2 * kB * J ^ 2 / varJ ≤ σ ∧
    (∀ var₁ var₂ : ℝ, 0 < var₁ → var₁ < var₂ →
      2 * kB * J ^ 2 / var₂ < 2 * kB * J ^ 2 / var₁) := by
  have hJ2 : 0 < J ^ 2 := sq_pos_of_pos hJ
  have hcoeff : 0 < varJ / J ^ 2 := div_pos hvar hJ2
  have hσ_pos : 0 < σ := by
    by_contra hle
    have hnonpos : (varJ / J ^ 2) * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcoeff.le (not_lt.mp hle)
    linarith
  have hbound : 2 * kB * J ^ 2 / varJ ≤ σ := by
    refine (div_le_iff₀ hvar).mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hTUR hJ2.le
    have hcancel : (varJ / J ^ 2) * σ * J ^ 2 = σ * varJ := by field_simp [hJ2.ne']
    linarith
  have hmono : ∀ var₁ var₂ : ℝ, 0 < var₁ → var₁ < var₂ →
      2 * kB * J ^ 2 / var₂ < 2 * kB * J ^ 2 / var₁ := by
    intro var₁ var₂ h1 h12
    exact div_lt_div_of_pos_left (mul_pos (mul_pos (by norm_num) hkB) hJ2) h1 h12
  exact ⟨hσ_pos, hbound, hmono⟩

/-- Exact 2D Ising correlation length `ξ₀ / δ` (`ν = 1`) as a function of reduced temperature `δ`. -/
noncomputable def ising2DCorrLen (ξ₀ δ : ℝ) : ℝ := ξ₀ / δ

/-- **2D Ising critical correlation divergence (Veatch et al. 2008 / Machta et al. 2011):**
approaching criticality (`δ → 0+`) strictly expands `ξ₀ / δ` and surpasses every finite length `L`. -/
theorem critical_correlation_divergence {ξ₀ : ℝ} (hξ : 0 < ξ₀) :
    (∀ δ₁ δ₂ : ℝ, 0 < δ₂ → δ₂ < δ₁ → ising2DCorrLen ξ₀ δ₁ < ising2DCorrLen ξ₀ δ₂) ∧
    (∀ L : ℝ, ∃ δ : ℝ, 0 < δ ∧ L < ising2DCorrLen ξ₀ δ) := by
  refine ⟨fun δ₁ δ₂ h2 h21 => div_lt_div_of_pos_left hξ h2 h21, fun L => ?_⟩
  let M : ℝ := max L 0 + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max L 0 := le_max_right L 0
    linarith
  have hLM : L < M := by
    have : L ≤ max L 0 := le_max_left L 0
    linarith
  refine ⟨ξ₀ / M, div_pos hξ hM_pos, ?_⟩
  unfold ising2DCorrLen
  have heq : ξ₀ / (ξ₀ / M) = M := by field_simp [hξ.ne', hM_pos.ne']
  rw [heq]
  exact hLM

end Domains.Criticality
