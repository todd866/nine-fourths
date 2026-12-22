import Unification.RegistrationHeat.WholeField
import Unification.RegistrationHeat.FoldThermo

/-!
# The field equation needs only that nothing is wasted

`field_equation_of_links` (`WholeField.lean`) takes `spent : ∀ p ∈ U, (W p).Spent`: in the limit the heat the matter takes,
less what leaves the links, is a vanishing share of the ball's weight. It used to take `Whole.Balanced`. This file shows that
the change is a real weakening and that it cannot be pushed to an exact statement on one ball.

* `balanced_iff_spent_and_linksNear`: `Balanced` is `Spent` together with the links staying near their own state
  (`D(links ‖ ρL) / w → 0`). The field equation never used the second part.
* `spent_and_links_not_balanced`: a whole with shrinking balls, no waste and no readout cost on every ball, whose links
  meet `Links` and `Area`, and which is not `Balanced` (the links undergo a local flip `X ⊗ 1`). So `Spent` is strictly
  weaker.
* `exact_zero_waste_forces_zero_heat`: on one ball, exact zero waste forces zero heat. Nothing is wasted only in the limit,
  never on a finite cut (17).
-/

namespace Unification.RegistrationCore.Spent

open Matrix Filter Topology
open Unification
open Unification.MeasurementAsErasure
open Unification.Geometry
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm)
open Unification.EntanglementEquilibrium
open Unification.RegistrationCore
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.FoldThermo
open Unification.RegistrationCore.LinkCone (LinkField CountsArea)
open Unification.RegistrationCore.CutStationarity (margL margM partialTraceLeft_kron
  partialTraceRight_kron mutualInfo_kron)
open scoped Kronecker

noncomputable section

local notation "π" => Real.pi


/-! ## `Balanced` is `Spent` and links near their own state -/

/-- **Exact decomposition of `Balanced`.**
`Balanced` splits into (i) asymptotic thrift `W.Spent` (`waste / w → 0`, i.e., Landauer's floor
`(heat − linksLost) / w → 0`), and (ii) link stationarity `D(links ‖ ρL) / w → 0`. -/
theorem balanced_iff_spent_and_linksNear {d : ℕ} (hd : 2 ≤ d)
    {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    (W : Whole d A M) :
    W.Balanced ↔ W.Spent ∧ Whole.Vanishes fun n u => quantumRelEnt ((W n).links u) (W n).ρL / W.w n := by
  have e : ∀ n u, (W n).unbalanced u / W.w n =
      W.wasted n u + quantumRelEnt ((W n).links u) (W n).ρL / W.w n := fun n u => by
    rw [(W n).unbalanced_eq, add_div, Whole.wasted]
  refine ⟨fun h => ⟨h.spent hd, fun u hu => ?_⟩, fun ⟨hs, hl⟩ u hu => by
    simpa [e] using (hs u hu).add (hl u hu)⟩
  refine squeeze_zero
    (fun n => div_nonneg (relEnt_nonneg (W n).ρL_faithful _) (W.w_pos hd n).le)
    (fun n => ?_) (h u hu)
  exact (le_add_of_nonneg_left (div_nonneg ((W n).waste_nonneg u) (W.w_pos hd n).le)).trans_eq (e n u).symm

/-! ## Counterexamples -/

/-! ### Refutation 1: Exact zero waste or `Conserves 1` on a cut forces zero heat -/

/-- **REFUTATION 1.** Exact zero waste on a ball (`waste u = 0`) forces `heat u = 0` and
`linksLost u = 0` (vacuum only). Likewise `Conserves 1` forces `heat u = 0` and `linksLost u = 0`.
Hence thrift ("no waste, ratio 1") can never hold exactly on finite cuts with nonzero matter. -/
theorem exact_zero_waste_forces_zero_heat {d : ℕ} {A M : Type*} [Fintype A] [DecidableEq A]
    [Fintype M] [DecidableEq M] (B : Ball d A M) (u : Fin d → ℝ) :
    (B.waste u = 0 → B.heat u = 0 ∧ B.linksLost u = 0) ∧
    (B.Conserves 1 → B.heat u = 0 ∧ B.linksLost u = 0) := by
  refine ⟨fun hw => ?_, fun hc => ?_⟩
  · have hh : B.heat u = 0 := by
      by_contra hne
      linarith [B.waste_pos u hne]
    exact ⟨hh, by linarith [B.books u]⟩
  · have hh : B.heat u = 0 := B.heat_eq_zero u hc
    have hw : B.waste u = 0 := by
      have h1 := B.waste_nonneg u
      have h2 := B.waste_le u hc
      linarith
    exact ⟨hh, by linarith [B.books u]⟩

/-! ### Helpers for explicit 2-level counterexamples (`Fin 2`, `Fin 1`) -/

/-- Standard two-level energy `E 0 = 0`, `E 1 = 1`. -/
def E2 : Fin 2 → ℝ := fun i => (i : ℝ)

theorem E2_nonconst : ∃ c e : Fin 2, E2 c ≠ E2 e := ⟨0, 1, by simp [E2]⟩

/-- Pauli `X` (bit-flip) on `ℂ²`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i ≠ j then 1 else 0

theorem pauliX_star : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- One-parameter unitary rotation `V(t) = √(1 - t)·1 + i√t·X` on `ℂ²`, for `t ∈ [0, 1]`. -/
def rotX (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (1 - t) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Complex.I * (Real.sqrt t : ℝ)) • pauliX

theorem rotX_star (t : ℝ) : (rotX t)ᴴ =
    ((Real.sqrt (1 - t) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sqrt t : ℝ)) • pauliX := by
  simp [rotX, conjTranspose_smul, pauliX_star, sub_eq_add_neg]

theorem rotX_unitary {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (rotX t)ᴴ * rotX t = 1 := by
  rw [rotX_star, rotX]
  calc _ = (((Real.sqrt (1 - t) * Real.sqrt (1 - t) : ℝ) : ℂ) - Complex.I * Complex.I *
        ((Real.sqrt t * Real.sqrt t : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, pauliX_mul_self]
        push_cast; module
    _ = 1 := by
        rw [Real.mul_self_sqrt (sub_nonneg.mpr h1), Real.mul_self_sqrt h0, Complex.I_mul_I]
        push_cast; simp

/-- The trivial 1-level density matrix on `Fin 1`. -/
def trivialState : DensityMatrix (Fin 1) := gibbs (fun _ : Fin 1 => (0 : ℝ)) 0

theorem trivialState_faithful : Faithful trivialState := gibbs_faithful _ _

/-- Local-link ball: `A = Fin 2` in `gibbs E2 1`, `M = Fin 1` in `trivialState`,
unitary `rotX t ⊗ 1` acting only on the links. -/
def localRotBall {ℓ : ℝ} (hℓ : 0 < ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Ball 4 (Fin 2) (Fin 1) where
  ℓ := ℓ
  ℓ_pos := hℓ
  ρL := gibbs E2 1
  ρL_faithful := gibbs_faithful E2 1
  ρ := trivialState
  faithful := trivialState_faithful
  U _ := rotX t ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)
  U_unitary _ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      rotX_unitary h0 h1, Matrix.one_mul, one_kronecker_one]

theorem localRotBall_after {ℓ : ℝ} (hℓ : 0 < ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (u : Fin 4 → ℝ) :
    (localRotBall hℓ h0 h1).after u =
      CutStationarity.kronDensity (unitaryConjDensity (rotX_unitary h0 h1) (gibbs E2 1)) trivialState := by
  refine DensityMatrix.ext ?_
  show (rotX t ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) * ((gibbs E2 1).mat ⊗ₖ trivialState.mat) *
      (rotX t ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ = _
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rfl

theorem energy_E2 (σ : DensityMatrix (Fin 2)) : energy E2 σ = (σ.mat 1 1).re := by
  unfold energy ham E2
  rw [Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.diag, Matrix.mul_diagonal]

theorem localRotBall_links {ℓ : ℝ} (hℓ : 0 < ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (u : Fin 4 → ℝ) :
    (localRotBall hℓ h0 h1).links u = unitaryConjDensity (rotX_unitary h0 h1) (gibbs E2 1) := by
  refine DensityMatrix.ext ?_
  rw [Ball.links, localRotBall_after]
  show partialTraceRight (_ ⊗ₖ _) = _
  rw [partialTraceRight_kron, trivialState.trace_eq_one, one_smul]

theorem localRotBall_matter {ℓ : ℝ} (hℓ : 0 < ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (u : Fin 4 → ℝ) :
    (localRotBall hℓ h0 h1).matter u = trivialState := by
  refine DensityMatrix.ext ?_
  rw [Ball.matter, localRotBall_after]
  show partialTraceLeft (_ ⊗ₖ _) = _
  rw [partialTraceLeft_kron, (unitaryConjDensity _ _).trace_eq_one, one_smul]

theorem localRotBall_zeros {ℓ : ℝ} (hℓ : 0 < ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (u : Fin 4 → ℝ) :
    (localRotBall hℓ h0 h1).heat u = 0 ∧
    (localRotBall hℓ h0 h1).waste u = 0 ∧
    (localRotBall hℓ h0 h1).readCost u = 0 ∧
    (localRotBall hℓ h0 h1).linksLost u = 0 := by
  have hm := localRotBall_matter hℓ h0 h1 u
  have hl := localRotBall_links hℓ h0 h1 u
  have ha := localRotBall_after hℓ h0 h1 u
  have hheat : (localRotBall hℓ h0 h1).heat u = 0 := by
    show modEnergy trivialState _ - modEnergy trivialState trivialState = 0
    rw [hm, sub_self]
  have hwaste : (localRotBall hℓ h0 h1).waste u = 0 := by
    unfold Ball.waste
    rw [hm, ha, mutualInfo_kron, add_zero]
    exact ((quantumRelEnt_nonneg_and_eq_zero_iff
      (ker_of_faithful trivialState_faithful trivialState)).2).2 rfl
  have hread : (localRotBall hℓ h0 h1).readCost u = 0 := by
    have hr := ((localRotBall hℓ h0 h1).blind_reading u).2.2
    linarith
  have hll : (localRotBall hℓ h0 h1).linksLost u = 0 := by
    linarith [(localRotBall hℓ h0 h1).books u]
  exact ⟨hheat, hwaste, hread, hll⟩

/-- Exact link heat of `localRotBall`: `t * (p₀ - p₁)`
(since `E2 0 = 0`, `E2 1 = 1`, `β = 1`, so `ln p₀ - ln p₁ = 1`). -/
theorem localRotBall_linkHeat {ℓ : ℝ} (hℓ : 0 < ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (u : Fin 4 → ℝ) :
    (localRotBall hℓ h0 h1).linkHeat u = t * (prob E2 1 0 - prob E2 1 1) := by
  set p₀ := prob E2 1 0
  set p₁ := prob E2 1 1
  have hl := localRotBall_links hℓ h0 h1 u
  have hdiag1 : (((localRotBall hℓ h0 h1).links u).mat 1 1).re = t * p₀ + (1 - t) * p₁ := by
    rw [hl]
    show ((rotX t * (gibbs E2 1).mat * (rotX t)ᴴ) 1 1).re = _
    simp only [rotX, gibbs, pauliX, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two]
    simp [Complex.mul_re, Complex.add_re]
    have ht := Real.mul_self_sqrt h0
    have h1t := Real.mul_self_sqrt (sub_nonneg.mpr h1)
    change _ = t * prob E2 1 0 + (1 - t) * prob E2 1 1
    linear_combination prob E2 1 0 * ht + prob E2 1 1 * h1t
  show modEnergy (gibbs E2 1) ((localRotBall hℓ h0 h1).links u) -
      modEnergy (gibbs E2 1) (gibbs E2 1) = _
  rw [modEnergy_gibbs, modEnergy_gibbs, energy_E2, energy_E2, hdiag1]
  simp only [gibbs, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  ring

theorem prob_E2_sub_pos : 0 < prob E2 1 0 - prob E2 1 1 := by
  unfold prob weight E2
  have hZ := partition_pos E2 1
  rw [sub_pos]
  apply div_lt_div_of_pos_right _ hZ
  exact Real.exp_lt_exp.mpr (by simp)

/-- Standard timelike unit rest frame `e₀ = (1, 0, 0, 0)`. -/
def restFrame0 : Fin 4 → ℝ := ![1, 0, 0, 0]

theorem isRestFrame_restFrame0 : IsRestFrame restFrame0 := by
  constructor
  · show restFrame0 ⬝ᵥ (minkowskiMatrix 4 *ᵥ restFrame0) = -1
    simp [restFrame0, dotProduct, mulVec, minkowskiMatrix, Fin.sum_univ_four]
  · simp [timeCoord, restFrame0]

/-! ### Refutation 2: Thrift (`Spent`, `waste = 0`, `readCost = 0`) + `Links` does NOT imply `Balanced` -/

/-- **REFUTATION 2 (thrift cannot derive `Balanced`, and `Spent` is strictly weaker than `Balanced`).**
There exists a whole `W` with shrinking balls `ℓ n → 0` such that:
- `W.Spent` holds (in fact `(W n).waste u = 0` and `(W n).readCost u = 0` identically);
- `W.Area η 0 0` and `W.Links η 0 c 0` hold (for every `CountsArea η c`), and `W.Reads ħ 0` holds;
- **yet `¬ W.Balanced`!** (The links undergo a local entropy-preserving flip `X ⊗ 1`, so
  `D(links ‖ ρL) = p₀ - p₁ > 0` while `w n → 0`.) -/
theorem spent_and_links_not_balanced {ħ η : ℝ} (hη : 0 < η) :
    ∃ W : Whole 4 (fun _ => Fin 2) (fun _ => Fin 1),
      Tendsto (fun n => (W n).ℓ) atTop (𝓝 0) ∧
      (∀ n u, (W n).waste u = 0 ∧ (W n).readCost u = 0) ∧
      W.Spent ∧ W.Reads ħ 0 ∧ W.Area η 0 0 ∧
      (∀ c, CountsArea η c → W.Links η 0 c 0) ∧
      ¬ W.Balanced := by
  let ℓ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hℓpos : ∀ n, 0 < ℓ n := fun n => by positivity
  have hℓ0 : Tendsto ℓ atTop (𝓝 0) := by
    simpa [ℓ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let W : Whole 4 (fun _ => Fin 2) (fun _ => Fin 1) := fun n =>
    localRotBall (hℓpos n) zero_le_one le_rfl
  have hArea : W.Area η 0 0 := fun u _ => by
    have h0 : ∀ n, W.areaErr η 0 0 n u = 0 := fun n => by
      dsimp only [Whole.areaErr, W]
      rw [(localRotBall_zeros (hℓpos n) zero_le_one le_rfl u).2.2.2]
      simp
    simp [h0]
  refine ⟨W, hℓ0,
    fun n u => ⟨(localRotBall_zeros (hℓpos n) zero_le_one le_rfl u).2.1,
                (localRotBall_zeros (hℓpos n) zero_le_one le_rfl u).2.2.1⟩,
    fun u _ => by
      have h0 : ∀ n, W.wasted n u = 0 := fun n => by
        dsimp only [Whole.wasted, W]
        rw [(localRotBall_zeros (hℓpos n) zero_le_one le_rfl u).2.1, zero_div]
      simp [h0],
    ⟨Matrix.isSymm_zero, fun u _ => by
      have h0 : ∀ n, W.heatErr ħ 0 n u = 0 := fun n => by
        dsimp only [Whole.heatErr, W]
        rw [(localRotBall_zeros (hℓpos n) zero_le_one le_rfl u).1]
        simp
      simp [h0]⟩,
    hArea,
    fun c hc => (Whole.links_iff_area hη hc hℓ0).mpr hArea,
    ?_⟩
  intro hbal
  have hlim := hbal restFrame0 isRestFrame_restFrame0
  set c₀ := prob E2 1 0 - prob E2 1 1
  have hc₀ : 0 < c₀ := prob_E2_sub_pos
  have hw0 : 0 < W.w 0 := W.w_pos (by norm_num) 0
  have hge : ∀ n, c₀ / W.w 0 ≤ (W n).unbalanced restFrame0 / W.w n := fun n => by
    have hwn : 0 < W.w n := W.w_pos (by norm_num) n
    have hle : W.w n ≤ W.w 0 := by
      show areaDeficitCoefficient 4 (ℓ n) ≤ areaDeficitCoefficient 4 (ℓ 0)
      rw [Unification.Geometry.SmallBall.areaDeficitCoefficient_four,
        Unification.Geometry.SmallBall.areaDeficitCoefficient_four]
      have hπ := Real.pi_pos
      have hℓle : ℓ n ≤ ℓ 0 := by
        dsimp only [ℓ]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        simp only [Nat.cast_zero]
        linarith
      gcongr
    have hunb : (W n).unbalanced restFrame0 = c₀ := by
      unfold Ball.unbalanced
      rw [(localRotBall_zeros (hℓpos n) zero_le_one le_rfl restFrame0).1,
        localRotBall_linkHeat (hℓpos n) zero_le_one le_rfl restFrame0]
      ring
    rw [hunb]
    exact div_le_div_of_nonneg_left hc₀.le hwn hle
  have h0 : c₀ / W.w 0 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall hge)
  linarith [div_pos hc₀ hw0]



end

end Unification.RegistrationCore.Spent

#print axioms Unification.RegistrationCore.Spent.balanced_iff_spent_and_linksNear
#print axioms Unification.RegistrationCore.Spent.exact_zero_waste_forces_zero_heat
#print axioms Unification.RegistrationCore.Spent.spent_and_links_not_balanced
