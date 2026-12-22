import Chapters.S10_QuantumHorizonBridge

/-!
# Chapter 11: Dark-Bulk Gravitational Excess and the Fold–Crumple–Relaxation Window

Formalizes two sharp thermodynamic signatures directly linking the spine to dark-bulk gravity
and cosmological / biological rise-and-relaxation windows:

1. **Dark-bulk gravitational excess (`dark_bulk_gravitational_excess`):**
   if luminous electromagnetic crust ticks carry minimum horizon area `δA_EM ≥ 4 ln 2 · ħ G_N · b_EM`
   and silent interior bulk modes contribute positive horizon area `δA_dark > 0` with zero extra
   EM crust ticks, the gravitational-to-luminous ratio obeys `δA_total / δA_EM = 1 + δA_dark / δA_EM > 1`
   and increases strictly with `δA_dark`.
2. **Fold–crumple–relaxation arch (`fold_crumple_relaxation_cycle`):**
   an unfolded substrate (`β = 0`) carries zero structural information; any non-degenerate fold
   (`∃ i j, E i ≠ E j`) at `β > 0` carries strictly positive information *and* strictly positive
   locked energy; full relaxation to a flat energy landscape (`∀ i j, E i = E j`) collapses
   structural information back to zero (heat death); and cumulative Landauer heat export grows
   strictly with tick count.
3. **Mid-epoch living window (`living_window_requires_mid_epoch_gradient`):**
   at zero sustained free-energy gradient (`P ≤ 0`), every active mediator collapses to `k = 0`;
   only inside a gradient-funded window (`upkeepEffort bath α k₂ ≤ P`) can a living system climb
   `k₁ → k₂ ≤ m`, multiply reversible states exponentially by `2^(k₂ - k₁)`, and strictly lower
   its total dissipation floor.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S11

open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S3
open DimensionalUnification.S9 DimensionalUnification.S10

/-- **Dark-bulk gravitational excess:** silent interior bulk modes contributing horizon area
`δA_dark > 0` above a luminous crust registration `δA_EM` (`1 ≤ b_EM`) force
`δA_total / δA_EM = 1 + δA_dark / δA_EM > 1`, growing strictly with `δA_dark` while producing
zero extra EM crust ticks. -/
theorem dark_bulk_gravitational_excess
    {ħ η δA_EM δA_dark : ℝ} {b_EM : ℕ}
    (hħ : 0 < ħ) (hη : 0 < η) (hb : 1 ≤ b_EM)
    (hEM : (4 * Real.log 2) * (ħ * (1 / (4 * ħ * η))) * (b_EM : ℝ) ≤ δA_EM)
    (hdark : 0 < δA_dark) :
    let δA_total : ℝ := δA_EM + δA_dark
    0 < δA_EM ∧
    δA_EM < δA_total ∧
    δA_total / δA_EM = 1 + δA_dark / δA_EM ∧
    1 < δA_total / δA_EM ∧
    (∀ d₁ d₂ : ℝ, d₁ < d₂ → (δA_EM + d₁) / δA_EM < (δA_EM + d₂) / δA_EM) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_pos : (0 : ℝ) < (b_EM : ℝ) := Nat.cast_pos.mpr hb
  have hcoeff : (4 * Real.log 2) * (ħ * (1 / (4 * ħ * η))) = Real.log 2 / η := by
    field_simp [hħ.ne', hη.ne']
  have hEM_pos : 0 < δA_EM := by
    have hlow : 0 < (4 * Real.log 2) * (ħ * (1 / (4 * ħ * η))) * (b_EM : ℝ) := by
      rw [hcoeff]
      exact mul_pos (div_pos hlog2 hη) hb_pos
    linarith
  have hratio : (δA_EM + δA_dark) / δA_EM = 1 + δA_dark / δA_EM := by
    field_simp [hEM_pos.ne']
  have hgt1 : 1 < (δA_EM + δA_dark) / δA_EM := by
    rw [hratio]
    linarith [div_pos hdark hEM_pos]
  have hmono : ∀ d₁ d₂ : ℝ, d₁ < d₂ → (δA_EM + d₁) / δA_EM < (δA_EM + d₂) / δA_EM := by
    intro d₁ d₂ hlt
    exact div_lt_div_of_pos_right (by linarith) hEM_pos
  exact ⟨hEM_pos, by linarith, hratio, hgt1, hmono⟩

/-- **Fold–crumple–relaxation cycle:**
1. unfolded start (`β = 0`) carries zero structural information;
2. any non-degenerate fold (`∃ i j, E i ≠ E j`) at `β > 0` carries strictly positive information
   and strictly positive locked energy;
3. heat-death relaxation (`∀ i j, E i = E j`) resets structural information to zero for every `β`;
4. cumulative Landauer heat export increases strictly with tick count. -/
theorem fold_crumple_relaxation_cycle
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → ℝ) :
    foldInfo E 0 = 0 ∧
    (∀ β : ℝ, 0 < β → (∃ i j : ι, E i ≠ E j) →
      0 < foldInfo E β ∧ 0 < lockedEnergy E β) ∧
    ((∀ i j : ι, E i = E j) → ∀ β : ℝ, foldInfo E β = 0) ∧
    (∀ (bath : ThermalBath) {b T₁ T₂ : ℕ}, 1 ≤ b → T₁ < T₂ →
      (T₁ : ℝ) * ((b : ℝ) * (bath.kT * Real.log 2)) <
        (T₂ : ℝ) * ((b : ℝ) * (bath.kT * Real.log 2))) := by
  have h0 : foldInfo E 0 = 0 := (fold_info_eq_zero_iff E 0).mpr (Or.inl rfl)
  have hmid : ∀ β : ℝ, 0 < β → (∃ i j : ι, E i ≠ E j) →
      0 < foldInfo E β ∧ 0 < lockedEnergy E β := by
    intro β hβ ⟨i₀, j₀, hne⟩
    have hnn : 0 ≤ foldInfo E β := by
      unfold foldInfo
      rw [infoDeficit_eq_relEntropy_uniform]
      exact gibbs_ineq_nonneg (gibbsDist E β) ProbDist.uniform (fun _ => by
        unfold ProbDist.uniform; positivity)
    have hnz : foldInfo E β ≠ 0 := by
      intro hz
      rcases (fold_info_eq_zero_iff E β).mp hz with hβ0 | hflat
      · linarith
      · exact hne (hflat i₀ j₀)
    have hpos : 0 < foldInfo E β := lt_of_le_of_ne hnn (Ne.symm hnz)
    have hle := fold_info_le_beta_locked E β
    have hlock : 0 < lockedEnergy E β := by
      by_contra hle0
      have hnp : β * lockedEnergy E β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (not_lt.mp hle0)
      linarith
    exact ⟨hpos, hlock⟩
  have hflat : (∀ i j : ι, E i = E j) → ∀ β : ℝ, foldInfo E β = 0 :=
    fun hf β => (fold_info_eq_zero_iff E β).mpr (Or.inr hf)
  have hheat : ∀ (bath : ThermalBath) {b T₁ T₂ : ℕ}, 1 ≤ b → T₁ < T₂ →
      (T₁ : ℝ) * ((b : ℝ) * (bath.kT * Real.log 2)) <
        (T₂ : ℝ) * ((b : ℝ) * (bath.kT * Real.log 2)) := by
    intro bath b T₁ T₂ hb hlt
    have hu : 0 < (b : ℝ) * (bath.kT * Real.log 2) :=
      mul_pos (Nat.cast_pos.mpr hb) (mul_pos bath.hkT (Real.log_pos (by norm_num)))
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hu
  exact ⟨h0, hmid, hflat, hheat⟩

/-- **Mid-epoch living window:** at zero gradient (`P ≤ 0`) every sustainable depth collapses to
`k = 0`, whereas inside a gradient-funded window (`upkeepEffort bath α k₂ ≤ P`), lifting
`k₁ → k₂ ≤ m` is sustainable, multiplies reversible states by `2^(k₂ - k₁)`, and strictly lowers
the total dissipation floor. -/
theorem living_window_requires_mid_epoch_gradient
    {bath : ThermalBath} {α P : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (P ≤ 0 → ∀ k : ℕ, upkeepEffort bath α k ≤ P → k = 0) ∧
    (∀ k₁ k₂ m : ℕ, k₁ < k₂ → k₂ ≤ m → upkeepEffort bath α k₂ ≤ P →
      upkeepEffort bath α k₁ < upkeepEffort bath α k₂ ∧
      upkeepEffort bath α k₂ ≤ P ∧
      Fintype.card (Fin k₂ → Bool) = 2 ^ (k₂ - k₁) * Fintype.card (Fin k₁ → Bool) ∧
      totalBridgeFloor bath m α k₂ < totalBridgeFloor bath m α k₁) := by
  refine ⟨fun hP k hk => zero_effort_trapped_at_crust hα0 (le_trans hk hP), ?_⟩
  intro k₁ k₂ m h12 h2m hbud
  have h := living_dimensional_ingress (bath := bath) h12 h2m hα0 hα1
  exact ⟨h.1, hbud, h.2.2.1, h.2.2.2.2.1⟩

end DimensionalUnification.S11
