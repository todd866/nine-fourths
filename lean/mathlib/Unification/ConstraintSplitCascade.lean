import Unification.Foundations
import Unification.SliceVsContainerDelta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constraint-Forced Split Cascades & Continuous Gaussian Super-Horizon Correlations

Formalizes two companion questions alongside `SliceVsContainerDelta`:

1. **No Free-Standing Low-D Turbulence (Constraint-Forced Split Cascade Ledger):**
   - `SplitCascadeLedger`: conserved energy injection `ε_in = ε_fwd + ε_inv` between forward
     small-scale erasure flux `ε_fwd` and upscale inverse-cascade condensation `ε_inv`.
   - `blocked_reset_forces_inverse_cascade`: blocking any part of forward reset (`ε_fwd < ε_in`)
     strictly forces `0 < ε_inv` (`invFrac = 1 - fwdFrac > 0`); full block converts 100% upscale.
   - `split_cascade_weyl_scaling_law`: instantiating `Foundations.RateBalance` & `WeylBand`
     with `α_f := ε_fwd / ε_in ∈ (0, 1]` yields zero-knob scaling ratios
     `k_d(ε_fwd) / k_d(ε_in) = α_f^(1/4)` and `N_3D(ε_fwd) / N_3D(ε_in) = α_f^(3/4)`.
   - `standing_constraint_heat_tradeoff`: net dissipation reduction condition for sustaining a
     standing constraint (`Q_constr < (1 - α_f^(3/4)) Q_3D`).

2. **Continuous Bivariate Gaussian Super-Horizon Mutual Information vs. 4D Causal-Diamond Ceiling:**
   - `gaussianMI ρ = -(1 / 2) log (1 - ρ²)`: exact mutual information for Gaussian correlation
     `ρ ∈ (-1, 1)`.
   - `gaussianMI_tendsto_atTop`: `gaussianMI ρ → +∞` as `ρ → 1⁻`.
   - `gaussian_slice_beats_causal_diamond`: for ANY finite 4D past causal-diamond type `Λ` and
     any Gaussian correlation `|ρ| > √(1 - |Λ|⁻²)`, `gaussianMI ρ` strictly exceeds
     `SliceVsContainerDelta.commonCause_info_le_log_card`'s finite-alphabet ceiling `log |Λ|`.
     *(Scope note: compares continuous real-valued Gaussian `gaussianMI` against
     discrete finite `Λ`, separating `ℝ` from finite sets rather than continuous 4D slice vs. container.)*
-/

namespace Unification.ConstraintSplitCascade

open Filter Topology

/-! ## Part 1: Constraint-Forced Split Cascade (`SplitCascadeLedger`) -/

/-- Conservation ledger for a constrained 3D turbulent flow splitting total injection `ε_in`
    between downscale small-scale erasure `ε_fwd` and upscale inverse condensation `ε_inv`. -/
structure SplitCascadeLedger where
  /-- Total energy injection rate `ε_in > 0`. -/
  ε_in : ℝ
  /-- Forward downscale cascade / dissipation flux `ε_fwd ≥ 0`. -/
  ε_fwd : ℝ
  /-- Upscale inverse cascade / large-scale structure formation flux `ε_inv ≥ 0`. -/
  ε_inv : ℝ
  /-- Positivity of total injection. -/
  hε_in : 0 < ε_in
  /-- Nonnegativity of forward flux. -/
  hε_fwd : 0 ≤ ε_fwd
  /-- Nonnegativity of inverse flux. -/
  hε_inv : 0 ≤ ε_inv
  /-- Exact flux conservation across scales. -/
  conserved : ε_in = ε_fwd + ε_inv

/-- Dimensionless forward-erasure fraction `α_f = ε_fwd / ε_in`. -/
noncomputable def SplitCascadeLedger.fwdFrac (L : SplitCascadeLedger) : ℝ :=
  L.ε_fwd / L.ε_in

/-- Dimensionless inverse-condensation fraction `α_inv = ε_inv / ε_in`. -/
noncomputable def SplitCascadeLedger.invFrac (L : SplitCascadeLedger) : ℝ :=
  L.ε_inv / L.ε_in

/-- **Blocked Reset Forces Inverse Cascade:**
    1. `fwdFrac + invFrac = 1` and `0 ≤ fwdFrac ≤ 1`;
    2. Blocking any portion of forward erasure (`ε_fwd < ε_in`) strictly forces positive upscale
       inverse flux (`0 < ε_inv`, equivalently `0 < invFrac`);
    3. Completely blocking forward reset (`ε_fwd = 0`) directs 100% of injected flux upscale. -/
theorem blocked_reset_forces_inverse_cascade (L : SplitCascadeLedger) :
    L.fwdFrac + L.invFrac = 1 ∧
    (0 ≤ L.fwdFrac ∧ L.fwdFrac ≤ 1) ∧
    (L.ε_fwd < L.ε_in ↔ 0 < L.ε_inv) ∧
    (L.ε_fwd = 0 → L.ε_inv = L.ε_in ∧ L.invFrac = 1) := by
  have hpos := L.hε_in
  have hsum : L.fwdFrac + L.invFrac = 1 := by
    unfold SplitCascadeLedger.fwdFrac SplitCascadeLedger.invFrac
    rw [← add_div, ← L.conserved, div_self hpos.ne']
  have hbounds : 0 ≤ L.fwdFrac ∧ L.fwdFrac ≤ 1 := by
    refine ⟨div_nonneg L.hε_fwd hpos.le, ?_⟩
    rw [SplitCascadeLedger.fwdFrac, div_le_one hpos]
    linarith [L.conserved, L.hε_inv]
  have hiff : L.ε_fwd < L.ε_in ↔ 0 < L.ε_inv := by
    constructor <;> intro h <;> linarith [L.conserved]
  have hzero : L.ε_fwd = 0 → L.ε_inv = L.ε_in ∧ L.invFrac = 1 := by
    intro h0
    have hinv : L.ε_inv = L.ε_in := by linarith [L.conserved]
    refine ⟨hinv, ?_⟩
    unfold SplitCascadeLedger.invFrac
    rw [hinv, div_self hpos.ne']
  exact ⟨hsum, hbounds, hiff, hzero⟩

/-- **Zero-Knob Split-Cascade Weyl Scaling (`α_f^(1/4)` Cutoff & `α_f^(3/4)` Mode Reduction):**
    In `d = 3` at viscosity `ν > 0` and IR wavenumber `kMin > 0`, replacing unconstrained flux
    `ε_in` by constrained forward flux `ε_fwd > 0` (`α_f := ε_fwd / ε_in`) inside
    `Foundations.RateBalance` (`A₁ = ε^(1/3)`, `β₁ = 2/3`, `A₂ = ν`, `β₂ = 2`) yields:
    1. Constrained cutoff ratio `b_fwd.kMax / b_in.kMax = α_f ^ (1 / 4 : ℝ)`;
    2. 3D Weyl mode-count ratio `b_fwd.modeCount / b_in.modeCount = α_f ^ (3 / 4 : ℝ)`;
    3. Strict cutoff and mode reduction (`kMax_fwd < kMax_in`, `modeCount_fwd < modeCount_in`)
       whenever `0 < ε_inv` (`ε_fwd < ε_in`). -/
theorem split_cascade_weyl_scaling_law (L : SplitCascadeLedger) (hfwd_pos : 0 < L.ε_fwd)
    {ν kMin : ℝ} (hν : 0 < ν) (hkMin : 0 < kMin) :
    let rb_in : Foundations.RateBalance :=
      ⟨L.ε_in ^ ((1 : ℝ) / 3), ν, 2 / 3, 2, Real.rpow_pos_of_pos L.hε_in _, hν, by norm_num⟩
    let rb_fwd : Foundations.RateBalance :=
      ⟨L.ε_fwd ^ ((1 : ℝ) / 3), ν, 2 / 3, 2, Real.rpow_pos_of_pos hfwd_pos _, hν, by norm_num⟩
    let b_in : Foundations.WeylBand :=
      ⟨3, kMin, rb_in.cutoff, hkMin, Foundations.rateBalance_cutoff_pos rb_in⟩
    let b_fwd : Foundations.WeylBand :=
      ⟨3, kMin, rb_fwd.cutoff, hkMin, Foundations.rateBalance_cutoff_pos rb_fwd⟩
    b_fwd.kMax / b_in.kMax = L.fwdFrac ^ ((1 : ℝ) / 4) ∧
    b_fwd.modeCount / b_in.modeCount = L.fwdFrac ^ ((3 : ℝ) / 4) ∧
    (0 < L.ε_inv → b_fwd.kMax < b_in.kMax ∧ b_fwd.modeCount < b_in.modeCount) := by
  intro rb_in rb_fwd b_in b_fwd
  have h13_in : 0 < L.ε_in ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos L.hε_in _
  have h13_fwd : 0 < L.ε_fwd ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hfwd_pos _
  have hk_in_pos : 0 < b_in.kMax := Foundations.rateBalance_cutoff_pos rb_in
  have hk_fwd_pos : 0 < b_fwd.kMax := Foundations.rateBalance_cutoff_pos rb_fwd
  have hα_pos : 0 < L.fwdFrac := div_pos hfwd_pos L.hε_in
  have hk_ratio : b_fwd.kMax / b_in.kMax = L.fwdFrac ^ ((1 : ℝ) / 4) := by
    dsimp [b_fwd, b_in, rb_fwd, rb_in, Foundations.RateBalance.cutoff]
    have hexp : (1 : ℝ) / ((2 : ℝ) - 2 / 3) = (3 : ℝ) / 4 := by norm_num
    rw [hexp, ← Real.div_rpow (div_pos h13_fwd hν).le (div_pos h13_in hν).le]
    have hfrac : (L.ε_fwd ^ ((1 : ℝ) / 3) / ν) / (L.ε_in ^ ((1 : ℝ) / 3) / ν) =
        L.fwdFrac ^ ((1 : ℝ) / 3) := by
      rw [div_div_div_cancel_right₀ hν.ne', ← Real.div_rpow hfwd_pos.le L.hε_in.le]
      rfl
    rw [hfrac, ← Real.rpow_mul hα_pos.le]
    congr 1
    norm_num
  have hRe_in_eq :
      rb_in.A₁ / (rb_in.A₂ * kMin ^ (rb_in.β₂ - rb_in.β₁)) =
        L.ε_in ^ ((1 : ℝ) / 3) / (ν * kMin ^ ((4 : ℝ) / 3)) := by
    dsimp [rb_in]
    rw [show (2 : ℝ) - 2 / 3 = 4 / 3 by norm_num]
  have hRe_fwd_eq :
      rb_fwd.A₁ / (rb_fwd.A₂ * kMin ^ (rb_fwd.β₂ - rb_fwd.β₁)) =
        L.ε_fwd ^ ((1 : ℝ) / 3) / (ν * kMin ^ ((4 : ℝ) / 3)) := by
    dsimp [rb_fwd]
    rw [show (2 : ℝ) - 2 / 3 = 4 / 3 by norm_num]
  have hm_in_eq :
      b_in.modeCount = (L.ε_in ^ ((1 : ℝ) / 3) / (ν * kMin ^ ((4 : ℝ) / 3))) ^ ((9 : ℝ) / 4) := by
    have hm := (Foundations.rateBalance_weyl_modeCount rb_in 3 hkMin).2
    change b_in.modeCount = _ at hm
    rw [hm, hRe_in_eq]
    congr 1
    dsimp [rb_in]
    norm_num
  have hm_fwd_eq :
      b_fwd.modeCount = (L.ε_fwd ^ ((1 : ℝ) / 3) / (ν * kMin ^ ((4 : ℝ) / 3))) ^ ((9 : ℝ) / 4) := by
    have hm := (Foundations.rateBalance_weyl_modeCount rb_fwd 3 hkMin).2
    change b_fwd.modeCount = _ at hm
    rw [hm, hRe_fwd_eq]
    congr 1
    dsimp [rb_fwd]
    norm_num
  have hbase_in_pos : 0 < L.ε_in ^ ((1 : ℝ) / 3) / (ν * kMin ^ ((4 : ℝ) / 3)) := by
    have : 0 < kMin ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hkMin _
    positivity
  have hbase_fwd_pos : 0 < L.ε_fwd ^ ((1 : ℝ) / 3) / (ν * kMin ^ ((4 : ℝ) / 3)) := by
    have : 0 < kMin ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hkMin _
    positivity
  have hm_in_pos : 0 < b_in.modeCount := by
    rw [hm_in_eq]
    exact Real.rpow_pos_of_pos hbase_in_pos _
  have hm_ratio : b_fwd.modeCount / b_in.modeCount = L.fwdFrac ^ ((3 : ℝ) / 4) := by
    rw [hm_fwd_eq, hm_in_eq, ← Real.div_rpow hbase_fwd_pos.le hbase_in_pos.le]
    have hk_ne : ν * kMin ^ ((4 : ℝ) / 3) ≠ 0 := by
      have : 0 < kMin ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hkMin _
      positivity
    have hfrac :
        (L.ε_fwd ^ ((1 : ℝ) / 3) / (ν * kMin ^ ((4 : ℝ) / 3))) /
          (L.ε_in ^ ((1 : ℝ) / 3) / (ν * kMin ^ ((4 : ℝ) / 3))) =
          L.fwdFrac ^ ((1 : ℝ) / 3) := by
      rw [div_div_div_cancel_right₀ hk_ne, ← Real.div_rpow hfwd_pos.le L.hε_in.le]
      rfl
    rw [hfrac, ← Real.rpow_mul hα_pos.le]
    congr 1
    norm_num
  refine ⟨hk_ratio, hm_ratio, fun hinv_pos => ?_⟩
  have halpha_lt1 : L.fwdFrac < 1 := by
    rw [SplitCascadeLedger.fwdFrac, div_lt_one L.hε_in]
    linarith [L.conserved]
  have halpha_pos : 0 < L.fwdFrac := div_pos hfwd_pos L.hε_in
  have hk_lt1 : L.fwdFrac ^ ((1 : ℝ) / 4) < 1 := by
    calc
      L.fwdFrac ^ ((1 : ℝ) / 4) < (1 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_lt_rpow halpha_pos.le halpha_lt1 (by norm_num)
      _ = 1 := Real.one_rpow _
  have hm_lt1 : L.fwdFrac ^ ((3 : ℝ) / 4) < 1 := by
    calc
      L.fwdFrac ^ ((3 : ℝ) / 4) < (1 : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_lt_rpow halpha_pos.le halpha_lt1 (by norm_num)
      _ = 1 := Real.one_rpow _
  rw [← hk_ratio, div_lt_one hk_in_pos] at hk_lt1
  rw [← hm_ratio, div_lt_one hm_in_pos] at hm_lt1
  exact ⟨hk_lt1, hm_lt1⟩

/-- **Standing-Constraint Thermodynamic Ledger:** Constraining forward flux reduces turbulent
    reset dissipation strictly below the unconstrained 3D dissipation rate (`Q_3D`) **if and only if**
    the cost `Q_constr` of maintaining the standing constraint itself stays below `(1 - α_f^(3/4)) Q_3D`. -/
theorem standing_constraint_heat_tradeoff (L : SplitCascadeLedger) (Q_3D Q_constr : ℝ) :
    L.fwdFrac ^ ((3 : ℝ) / 4) * Q_3D + Q_constr < Q_3D ↔
      Q_constr < (1 - L.fwdFrac ^ ((3 : ℝ) / 4)) * Q_3D := by
  constructor <;> intro h <;> linarith

/-! ## Part 2: Continuous Gaussian Super-Horizon Correlation vs. 4D Causal-Diamond Ceiling -/

/-- Exact bivariate Gaussian mutual information `I(X; Y) = -(1 / 2) log(1 - ρ²)` in nats
    for correlation coefficient `ρ` with `|ρ| < 1`. -/
noncomputable def gaussianMI (ρ : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)

@[simp]
theorem gaussianMI_zero : gaussianMI 0 = 0 := by
  simp [gaussianMI]

theorem gaussianMI_pos {ρ : ℝ} (hρ_ne : ρ ≠ 0) (hρ_lt : |ρ| < 1) :
    0 < gaussianMI ρ := by
  have hsq_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ_ne
  have hsq_lt1 : ρ ^ 2 < 1 := by
    have habs : |ρ| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg ρ]) hρ_lt
    simpa [sq_abs] using habs
  have h1m_pos : 0 < 1 - ρ ^ 2 := by linarith
  have h1m_lt1 : 1 - ρ ^ 2 < 1 := by linarith
  have hlog_neg : Real.log (1 - ρ ^ 2) < 0 := Real.log_neg h1m_pos h1m_lt1
  unfold gaussianMI
  linarith

theorem gaussianMI_strictMonoOn : StrictMonoOn gaussianMI (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hsq_lt : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [hx.1]) hxy
  have hy_pos : 0 < 1 - y ^ 2 := by
    have : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    linarith
  have hlog_lt : Real.log (1 - y ^ 2) < Real.log (1 - x ^ 2) :=
    Real.log_lt_log hy_pos (by linarith)
  unfold gaussianMI
  linarith

/-- As Gaussian correlation approaches unity (`ρ → 1⁻`), `gaussianMI ρ → +∞` (unbounded
    mutual information in the continuous field, unlike any finite 4D causal diamond). -/
theorem gaussianMI_tendsto_atTop :
    Tendsto gaussianMI (𝓝[<] 1) atTop := by
  have hlim_sub : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun ρ : ℝ => (1 : ℝ) - ρ ^ 2) :=
        continuous_const.sub (continuous_pow 2)
      have h0 : Tendsto (fun ρ : ℝ => (1 : ℝ) - ρ ^ 2) (𝓝[<] 1) (𝓝 (1 - (1 : ℝ) ^ 2)) :=
        (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using h0
    · have hIoo : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [hIoo] with ρ hρ
      change 0 < 1 - ρ ^ 2
      have : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
      linarith
  have hlog_bot : Tendsto (fun ρ : ℝ => Real.log (1 - ρ ^ 2)) (𝓝[<] 1) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hlim_sub).congr fun _ => rfl
  have hneg_log : Tendsto (fun ρ : ℝ => -Real.log (1 - ρ ^ 2)) (𝓝[<] 1) atTop :=
    Filter.tendsto_neg_atTop_iff.mpr hlog_bot
  have hhalf : Tendsto (fun ρ : ℝ => (1 / 2 : ℝ) * (-Real.log (1 - ρ ^ 2))) (𝓝[<] 1) atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hneg_log
  refine hhalf.congr fun ρ => ?_
  unfold gaussianMI
  ring

/-- **Continuous Gaussian MI Exceeds Finite Alphabet Ceiling (`log |Λ|`):**
    For ANY finite `[Fintype Λ] [Nonempty Λ]` and ANY Gaussian correlation `ρ` satisfying
    `√(1 - |Λ|⁻²) < |ρ|` and `|ρ| < 1`, `SliceVsContainerDelta.commonCause_info_le_log_card`
    gives `I ≤ log |Λ|`, whereas `log |Λ| < gaussianMI ρ`.
    *(Audit note: compares continuous real-valued Gaussian `gaussianMI` against discrete finite
    `Λ` — an unbound continuous-vs-finite separation rather than continuous 4D slice vs. container.)* -/
theorem gaussian_slice_beats_causal_diamond {Λ P₁ P₂ : Type*}
    [Fintype Λ] [Nonempty Λ] [Fintype P₁] [Fintype P₂]
    (pΛ : Landauer.ProbDist Λ) (q₁ : Λ → Landauer.ProbDist P₁) (q₂ : Λ → Landauer.ProbDist P₂)
    {ρ : ℝ} (hρ_gt : Real.sqrt (1 - (Fintype.card Λ : ℝ) ^ (-2 : ℝ)) < |ρ|)
    (hρ_lt : |ρ| < 1) :
    FeedbackBound.mutualInfo (SliceVsContainerDelta.commonCauseJoint pΛ q₁ q₂) ≤
      Real.log (Fintype.card Λ : ℝ) ∧
    Real.log (Fintype.card Λ : ℝ) < gaussianMI ρ := by
  refine ⟨(SliceVsContainerDelta.commonCause_info_le_log_card pΛ q₁ q₂).2, ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card Λ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card Λ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hinv_le : (Fintype.card Λ : ℝ) ^ (-2 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hcard_pos.le, Real.rpow_two]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hcard_ge1)
  have hrad_nonneg : 0 ≤ 1 - (Fintype.card Λ : ℝ) ^ (-2 : ℝ) := by linarith
  have hsq_lt : 1 - (Fintype.card Λ : ℝ) ^ (-2 : ℝ) < ρ ^ 2 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - (Fintype.card Λ : ℝ) ^ (-2 : ℝ)) :=
      Real.sqrt_nonneg _
    have hsq := mul_self_lt_mul_self hsqrt_nonneg hρ_gt
    rw [Real.mul_self_sqrt hrad_nonneg, ← pow_two, sq_abs] at hsq
    exact hsq
  have h1m_pos : 0 < 1 - ρ ^ 2 := by
    have habs : |ρ| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg ρ]) hρ_lt
    have : ρ ^ 2 < 1 := by simpa [sq_abs] using habs
    linarith
  have h1m_lt : 1 - ρ ^ 2 < (Fintype.card Λ : ℝ) ^ (-2 : ℝ) := by linarith
  have hlog_lt : Real.log (1 - ρ ^ 2) < (-2 : ℝ) * Real.log (Fintype.card Λ : ℝ) := by
    have hrpow_pos : 0 < (Fintype.card Λ : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hcard_pos _
    have h1 := Real.log_lt_log h1m_pos h1m_lt
    rwa [Real.log_rpow hcard_pos] at h1
  unfold gaussianMI
  linarith

end Unification.ConstraintSplitCascade

#print axioms Unification.ConstraintSplitCascade.blocked_reset_forces_inverse_cascade
#print axioms Unification.ConstraintSplitCascade.split_cascade_weyl_scaling_law
#print axioms Unification.ConstraintSplitCascade.standing_constraint_heat_tradeoff
#print axioms Unification.ConstraintSplitCascade.gaussianMI_zero
#print axioms Unification.ConstraintSplitCascade.gaussianMI_pos
#print axioms Unification.ConstraintSplitCascade.gaussianMI_strictMonoOn
#print axioms Unification.ConstraintSplitCascade.gaussianMI_tendsto_atTop
#print axioms Unification.ConstraintSplitCascade.gaussian_slice_beats_causal_diamond
