import DimensionalUnification.Core.Chain

/-!
# The chain is not empty

The inputs of `Chain.Registers` hold together with matter present: dust, at one point, in every dimension `d ≥ 1`. Nothing
is wasted there and the energy is not zero. One point carries no derivatives, so this checks the thermodynamic inputs
together with the pointwise kinematics, and not the differential ones.
-/

namespace DimensionalUnification.Chain

open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.S6
open Matrix

noncomputable section

/-- Every nonnegative number is the entropy of the record of some finite quantum state. -/
theorem exists_registered {s : ℝ} (hs : 0 ≤ s) :
    ∃ (n : ℕ) (ψ : Fin n → ℂ) (h : ∑ i, Complex.normSq (ψ i) = 1), 0 < n ∧ shannonEntropy (bornDist ψ h) = s := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp s)
  let q : ℝ → Fin (m + 1) → ℝ := fun t i => (1 - t) * (if i = 0 then 1 else 0) + t * (1 / ((m : ℝ) + 1))
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let f : ℝ → ℝ := fun t => ∑ i, Real.negMulLog (q t i)
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (by fun_prop)
  have h0 : f 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = 0 <;> simp [q, hi]
  have h1 : s ≤ f 1 := by
    have : f 1 = Real.log ((m : ℝ) + 1) := by
      simp only [f, q, sub_self, zero_mul, one_mul, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Real.negMulLog, one_div, Real.log_inv]
      push_cast
      field_simp
    rw [this, Real.le_log_iff_exp_le hm1]
    linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf ⟨h0.le.trans hs, h1⟩
  have hq : ∀ i, 0 ≤ q t i := fun i =>
    add_nonneg (mul_nonneg (by linarith [ht.2]) (by split_ifs <;> norm_num)) (mul_nonneg ht.1 (by positivity))
  have hn : ∀ i, Complex.normSq ((Real.sqrt (q t i) : ℝ) : ℂ) = q t i := fun i => by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hq i)]
  have hsum : ∑ i, q t i = 1 := by
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  refine ⟨m + 1, fun i => ((Real.sqrt (q t i) : ℝ) : ℂ), by simp only [hn, hsum], Nat.succ_pos _, ?_⟩
  rw [← hft]
  simp only [shannonEntropy, bornDist, hn, f, Real.negMulLog, ← Finset.sum_neg_distrib, neg_mul]

/-- A crossing that registers `s` and wastes nothing. -/
theorem exists_crossing (bath : ThermalBath) {s : ℝ} (hs : 0 ≤ s) :
    ∃ X : Crossing bath, X.registered = s ∧ X.clear.heat = bath.kT * s := by
  obtain ⟨n, ψ, h, hn, hH⟩ := exists_registered hs
  exact ⟨{ n := n, ψ := ψ, unit := h, blank := ⟨0, hn⟩
           clear := { initial := bornDist ψ h, final := ProbDist.pointMass ⟨0, hn⟩, heat := bath.kT * s
                      second_law := by rw [shannonEntropy_pointMass, sub_zero, hH] }
           starts := rfl, ends := rfl }, hH, rfl⟩

/-- Dust: energy at rest and nothing else. -/
def dust (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if (i : ℕ) = 0 then 1 else 0

theorem dust_symm (d : ℕ) : (dust d).IsSymm := by simp [dust, Matrix.IsSymm, diagonal_transpose]

theorem dust_quad_nonneg {d : ℕ} (k : Fin d → ℝ) : 0 ≤ k ⬝ᵥ (dust d *ᵥ k) := by
  simp only [dust, mulVec_diagonal, dotProduct]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · nlinarith [mul_self_nonneg (k i)]
  · simp

/-- Horizons through one point filled with dust, in units where `ħ = η = κ = c = 1`. -/
def dustHorizon (d : ℕ) : HorizonGeometry d where
  T := dust d
  R := (2 * Real.pi) • dust d
  T_symm := dust_symm d
  R_symm := (dust_symm d).smul _
  η := 1
  η_pos := one_pos
  ħ := 1
  ħ_pos := one_pos
  κ := 1
  κ_pos := one_pos
  c := 1
  c_pos := one_pos
  deltaQ k := k ⬝ᵥ (dust d *ᵥ k)
  deltaA k := k ⬝ᵥ (((2 * Real.pi) • dust d) *ᵥ k)
  TU := 1 / (2 * Real.pi)
  heat_flux _ _ := by simp
  unruh_temp := by simp
  raychaudhuri_area _ _ := by simp

/-- The field at one point. -/
def dustField (d : ℕ) : SpacetimeHorizonField Unit d where
  T _ := dust d
  R _ := (2 * Real.pi) • dust d
  bianchi _ f _ := ⟨f () + (1 / 2 : ℝ) * minkowskiTrace ((2 * Real.pi) • dust d), fun _ => rfl⟩
  η := 1
  η_pos := one_pos
  ħ := 1
  ħ_pos := one_pos
  c := 1
  c_pos := one_pos
  horizon _ := dustHorizon d
  horizon_T _ := rfl
  horizon_R _ := rfl
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

/-- **The inputs of the chain hold together with matter present**, and nothing is wasted. -/
theorem exists_registers {d : ℕ} (hd : 1 ≤ d) :
    (∃ R : Registers (dustField d), ∀ x k hk, (R.crossing x k hk).waste = 0) ∧ (dustField d).T () ≠ 0 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have area : ∀ k : Fin d → ℝ, (dustHorizon d).deltaA k = 2 * Real.pi * (k ⬝ᵥ (dust d *ᵥ k)) := fun k => by
    simp [dustHorizon, smul_mulVec]
  have hs : ∀ k : Fin d → ℝ, 0 ≤ (dustHorizon d).deltaA k := fun k => by
    rw [area]; exact mul_nonneg (by positivity) (dust_quad_nonneg k)
  choose X hX hQ using fun k : Fin d → ℝ => exists_crossing (horizonBath (dustHorizon d)) (hs k)
  have hT : ∀ k, (dustHorizon d).deltaQ k = (X k).clear.heat := fun k => by
    rw [hQ, area]
    change k ⬝ᵥ (dust d *ᵥ k) = 1 / (2 * Real.pi) * _
    field_simp
  refine ⟨⟨⟨fun _ k _ => X k, fun _ k _ => hT k, fun _ k _ => ?_⟩, fun _ k _ => ?_⟩, fun h => ?_⟩
  · exact (one_mul _).trans (hX k).symm
  · change (X k).waste = 0
    rw [Crossing.waste, hX, hQ, sub_self]
  · have := congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩
    simp [dustField, dust] at this

end

end DimensionalUnification.Chain

#print axioms DimensionalUnification.Chain.exists_registers
