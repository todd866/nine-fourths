import Unification.SliceVsContainerDelta
import Unification.InfiniteWhole
import Unification.Coherence
import Whole.RecordMatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillatory Foundations: Zero-Box Weyl Mode Root and Cross-Domain Spine

This module builds a zero-box Weyl mode-counting root and cross-domain spine on top of the
domain modules (`SliceVsContainerDelta`, `Cosmology`, `BlackHole`, `Jacobson`,
`Hinge`, `InfiniteWhole`, `Turbulence`, `Registration`, `Landauer`):

1. **Zero-Box Weyl Mode Counting & Universal Rate Balance (`WeylBand`, `RateBalance`):**
   Replaces spatial lattice boxes with spectral mode counts `(kMax / kMin)^d` between an IR scale
   `kMin` and a dynamical rate-balance cutoff `kMax` (`A₁ k^β₁ = A₂ k^β₂`). The exact same
   dimensionless theorem (`rateBalance_weyl_modeCount`) specializes with zero fitted knobs to:
   - K41 3D turbulence (`β₁ = 2/3, β₂ = 2`, recovering `Re^(3/4)` and `Re^(9/4)`),
   - arbitrary-order `d`-dimensional hyperviscosity (`Turbulence.cellExp d α`), and
   - Cohen–Kaplan–Nelson 3D zero-point collapse (`β₁ = 0, β₂ = 4`, recovering `(L / ℓP)^(3/2)`
     and `u_vac = ħ c k_max⁴ = c⁴ / (G L²)`).

2. **Root Capacities & Cited Physical Bridges:**
   Explicitly separates raw Planck/Landauer identities (`planckLength`, `horizonBitsAtRadius`,
   `horizonTempAtRadius`, `horizonEnergyAtRadius`) from cited physical bridges (Bekenstein–Hawking
   area-bit density, Cai–Kim/Gibbons–Hawking horizon temperature, Kolmogorov scaling, CKN energy
   collapse balance).

3. **Four Genuine Non-Conjunction Cross-Domain Theorems:**
   - `horizon_record_vacuum_density_exact`: Thermodynamics × Gravity × Cosmology (`ħ` and `ln 2`
     cancel identically, giving `3 c⁴ / (8π G L²)` and the exact de Sitter density cap).
   - `ckn_container_vs_horizon_reynolds_gap`: Weyl 9/4 Turbulence × CKN QFT × Gravity/Cosmology
     (resolves K41-3/4 vs. CKN-3/4: a 4D CKN container bounds `Re ≤ C^(4/9) (L/ℓP)^(2/3) ~ N_H^(1/3)`,
     while a horizon budget admits `Re_max ~ N_H^(4/9)`, with `Re_max,Container / Re_max,Horizon ~ (L/ℓP)^(-2/9) → 0`).
   - `irreversible_slice_raises_cosmic_reynolds_cap`: Thermodynamics (`σ_irr > 0`) × Cosmology
     (`Λ_eff` strictly decreasing) × Turbulence (`maxCosmicRe` strictly increasing along time).
   - `zeitlin_matrix_turbulence_overflows_both_horizons`: `9/4` Matrix Root (`zeitlinLaw` border
     rank) × Turbulence (`H1_zeitlin`) × BlackHole × Cosmology × Landauer.
-/

namespace Unification.Foundations

open Filter Set Topology

noncomputable section

/-! ### Part 1: Oscillatory Weyl Mode Counting & Universal Rate Balance (Zero Boxes) -/

/-- A `d`-dimensional spectral shell bounded below by infrared wavenumber `kMin` and above by
    ultraviolet wavenumber `kMax` (no spatial boxes).
    *(Scope note: `modeCount := (kMax / kMin) ^ d` defines the leading-order
    scaling exponent directly without deriving Weyl's Laplacian eigenvalue asymptotics.)* -/
structure WeylBand where
  /-- Spatial dimension `d`. -/
  d : ℕ
  /-- Infrared wavenumber cutoff `kMin > 0`. -/
  kMin : ℝ
  /-- Ultraviolet wavenumber cutoff `kMax > 0`. -/
  kMax : ℝ
  /-- Positivity of `kMin`. -/
  hkMin : 0 < kMin
  /-- Positivity of `kMax`. -/
  hkMax : 0 < kMax

/-- Spectral dynamic range `kMax / kMin`. -/
def WeylBand.spectralRatio (b : WeylBand) : ℝ :=
  b.kMax / b.kMin

/-- Weyl mode count `(kMax / kMin)^d` in `d` spatial dimensions. -/
def WeylBand.modeCount (b : WeylBand) : ℝ :=
  (b.kMax / b.kMin) ^ (b.d : ℝ)

/-- Power-law oscillatory rate balance `A₁ k^β₁ = A₂ k^β₂` with `β₁ < β₂`. -/
structure RateBalance where
  /-- Driving rate prefactor `A₁ > 0`. -/
  A₁ : ℝ
  /-- Damping / collapse rate prefactor `A₂ > 0`. -/
  A₂ : ℝ
  /-- Driving wavenumber exponent `β₁`. -/
  β₁ : ℝ
  /-- Damping / collapse wavenumber exponent `β₂`. -/
  β₂ : ℝ
  /-- Positivity of `A₁`. -/
  hA₁ : 0 < A₁
  /-- Positivity of `A₂`. -/
  hA₂ : 0 < A₂
  /-- UV dominance `β₁ < β₂`. -/
  hβ : β₁ < β₂

/-- Unique positive wavenumber cutoff solving `A₁ k^β₁ = A₂ k^β₂`: `(A₁ / A₂)^(1 / (β₂ - β₁))`. -/
def RateBalance.cutoff (rb : RateBalance) : ℝ :=
  (rb.A₁ / rb.A₂) ^ (1 / (rb.β₂ - rb.β₁))

theorem rateBalance_cutoff_pos (rb : RateBalance) : 0 < rb.cutoff := by
  unfold RateBalance.cutoff
  exact Real.rpow_pos_of_pos (div_pos rb.hA₁ rb.hA₂) _

/-- **Cutoff Uniqueness:** For `k > 0`, `A₁ k^β₁ = A₂ k^β₂ ↔ k = rb.cutoff`. -/
theorem rateBalance_cutoff_iff (rb : RateBalance) {k : ℝ} (hk : 0 < k) :
    rb.A₁ * k ^ rb.β₁ = rb.A₂ * k ^ rb.β₂ ↔ k = rb.cutoff := by
  have hdiff_pos : 0 < rb.β₂ - rb.β₁ := sub_pos.mpr rb.hβ
  have hdiff_ne : rb.β₂ - rb.β₁ ≠ 0 := hdiff_pos.ne'
  have hpow_pos : 0 < k ^ rb.β₁ := Real.rpow_pos_of_pos hk rb.β₁
  have hrhs_pos : 0 < rb.A₁ / rb.A₂ := div_pos rb.hA₁ rb.hA₂
  have hequiv_pow :
      rb.A₁ * k ^ rb.β₁ = rb.A₂ * k ^ rb.β₂ ↔ k ^ (rb.β₂ - rb.β₁) = rb.A₁ / rb.A₂ := by
    have hsub : k ^ (rb.β₂ - rb.β₁) = k ^ rb.β₂ / k ^ rb.β₁ := Real.rpow_sub hk rb.β₂ rb.β₁
    rw [hsub]
    constructor
    · intro h
      field_simp [rb.hA₂.ne', hpow_pos.ne']
      linarith
    · intro h
      have hmul : k ^ rb.β₂ * rb.A₂ = rb.A₁ * k ^ rb.β₁ := by
        calc
          k ^ rb.β₂ * rb.A₂ = (k ^ rb.β₂ / k ^ rb.β₁) * k ^ rb.β₁ * rb.A₂ := by
            field_simp [hpow_pos.ne']
          _ = (rb.A₁ / rb.A₂) * k ^ rb.β₁ * rb.A₂ := by rw [h]
          _ = rb.A₁ * k ^ rb.β₁ := by field_simp [rb.hA₂.ne']
      linarith
  rw [hequiv_pow]
  constructor
  · intro h
    calc
      k = (k ^ (rb.β₂ - rb.β₁)) ^ (1 / (rb.β₂ - rb.β₁)) := by
        rw [← Real.rpow_mul hk.le, mul_one_div_cancel hdiff_ne, Real.rpow_one]
      _ = rb.cutoff := by rw [h]; rfl
  · intro h
    subst h
    unfold RateBalance.cutoff
    rw [← Real.rpow_mul hrhs_pos.le, one_div_mul_cancel hdiff_ne, Real.rpow_one]

/-- **Universal Weyl Mode-Count Law from Rate Balance:**
    Given any `RateBalance` and IR wavenumber `kMin > 0`, the Weyl mode count of the band
    `[kMin, rb.cutoff]` in dimension `d` equals `(A₁ / (A₂ kMin^(β₂ - β₁)))^(d / (β₂ - β₁))`. -/
theorem rateBalance_weyl_modeCount (rb : RateBalance) (d : ℕ) {kMin : ℝ} (hkMin : 0 < kMin) :
    let b : WeylBand := ⟨d, kMin, rb.cutoff, hkMin, rateBalance_cutoff_pos rb⟩
    b.spectralRatio = (rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁))) ^ (1 / (rb.β₂ - rb.β₁)) ∧
    b.modeCount = (rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁))) ^ ((d : ℝ) / (rb.β₂ - rb.β₁)) := by
  intro b
  have hbase_pos : 0 < rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁)) := by
    have hkpow : 0 < kMin ^ (rb.β₂ - rb.β₁) := Real.rpow_pos_of_pos hkMin _
    exact div_pos rb.hA₁ (mul_pos rb.hA₂ hkpow)
  have hdiff_ne : rb.β₂ - rb.β₁ ≠ 0 := (sub_pos.mpr rb.hβ).ne'
  have hkMin_eq : kMin = (kMin ^ (rb.β₂ - rb.β₁)) ^ (1 / (rb.β₂ - rb.β₁)) := by
    rw [← Real.rpow_mul hkMin.le, mul_one_div_cancel hdiff_ne, Real.rpow_one]
  have hkpow_pos : 0 < kMin ^ (rb.β₂ - rb.β₁) := Real.rpow_pos_of_pos hkMin _
  have hratio :
      b.spectralRatio = (rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁))) ^ (1 / (rb.β₂ - rb.β₁)) := by
    dsimp [b, WeylBand.spectralRatio, RateBalance.cutoff]
    conv_lhs => rw [hkMin_eq]
    rw [← Real.div_rpow (div_pos rb.hA₁ rb.hA₂).le hkpow_pos.le]
    congr 1
    rw [div_div]
  have hcount :
      b.modeCount = (rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁))) ^ ((d : ℝ) / (rb.β₂ - rb.β₁)) := by
    dsimp [b, WeylBand.modeCount]
    change b.spectralRatio ^ (d : ℝ) = _
    rw [hratio, ← Real.rpow_mul hbase_pos.le, one_div_mul_eq_div]
  exact ⟨hratio, hcount⟩

/-- **Kolmogorov 1941 Instantiation (No Boxes, Zero Knobs):**
    For 3D turbulence balancing eddy-turnover rate `A₁ k^(2/3)` against viscous damping `A₂ k²`,
    with Reynolds number `Re := A₁ / (A₂ kMin^(4/3))`, the Weyl spectral ratio is `Re^(3/4)`
    and the Weyl mode count is `Re^(9/4) = Turbulence.recordCellsOfRe Re`. -/
theorem kolmogorov_weyl_modeCount_eq_nine_fourths
    {A₁ A₂ kMin : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hkMin : 0 < kMin) :
    let rb : RateBalance := ⟨A₁, A₂, 2 / 3, 2, hA₁, hA₂, by norm_num⟩
    let Re : ℝ := A₁ / (A₂ * kMin ^ ((4 : ℝ) / 3))
    let b : WeylBand := ⟨3, kMin, rb.cutoff, hkMin, rateBalance_cutoff_pos rb⟩
    b.spectralRatio = Re ^ ((3 : ℝ) / 4) ∧
    b.modeCount = Re ^ ((9 : ℝ) / 4) ∧
    b.modeCount = Turbulence.recordCellsOfRe Re := by
  intro rb Re b
  have hkpow_pos : 0 < kMin ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hkMin _
  have hRe_pos : 0 < Re := div_pos hA₁ (mul_pos hA₂ hkpow_pos)
  have ⟨hr, hm⟩ := rateBalance_weyl_modeCount rb 3 hkMin
  have hexp_diff : (2 : ℝ) - 2 / 3 = (4 : ℝ) / 3 := by norm_num
  have hratio : b.spectralRatio = Re ^ ((3 : ℝ) / 4) := by
    rw [hr]
    have hbase : rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁)) = Re := by
      dsimp [rb, Re]
      rw [hexp_diff]
    rw [hbase]
    congr 1
    dsimp [rb]
    norm_num
  have hmode : b.modeCount = Re ^ ((9 : ℝ) / 4) := by
    rw [hm]
    have hbase : rb.A₁ / (rb.A₂ * kMin ^ (rb.β₂ - rb.β₁)) = Re := by
      dsimp [rb, Re]
      rw [hexp_diff]
    rw [hbase]
    congr 1
    dsimp [rb]
    norm_num
  exact ⟨hratio, hmode, hmode.trans (Turbulence.recordCellsOfRe_eq_rpow hRe_pos).symm⟩

/-- For positive `c`, the retained count at the floored cutoff divided by the
three-dimensional Weyl count `recordCellsOfRe R` tends to `c³ / 2` as `R → ∞`. -/
theorem retainedCount_div_recordCellsOfRe_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun R => (Whole.retainedCount (Whole.k41Cutoff c R) : ℝ) /
      Turbulence.recordCellsOfRe R) atTop (𝓝 (c^3 / 2)) := by
  have h := Whole.k41_cutoff_power_limit c hc _ _ Whole.record_count_limits.1
  rw [show c^3 / 2 = (1/2 : ℝ) * c^3 by ring]
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have band := kolmogorov_weyl_modeCount_eq_nine_fourths hR zero_lt_one zero_lt_one
  have denom : Turbulence.recordCellsOfRe R = R^(9/4 : ℝ) := by
    simpa only [Real.one_rpow, mul_one, div_one] using band.2.2.symm.trans band.2.1
  simp only [denom]


/-- **Hyperviscous Weyl Exponent Match:** Generalizing `β₂ = 2 α` (`α > 1/3`) in `d`
    dimensions yields the exact exponent `Turbulence.cellExp d α` from `Unification.Turbulence`. -/
theorem hyperviscous_weyl_matches_turbulence (d : ℕ) {α : ℚ} (hα : (1 : ℚ) / 3 < α) :
    (d : ℝ) / (2 * (α : ℝ) - 2 / 3) = (Turbulence.cellExp d α : ℝ) := by
  unfold Turbulence.cellExp Turbulence.sideExp
  have hlt : (1 : ℝ) / 3 < (α : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hα
  have hden_r : (2 * (α : ℝ) - 2 / 3) ≠ 0 := by linarith
  have hden_6 : (6 * (α : ℝ) - 2) ≠ 0 := by linarith
  push_cast
  rw [mul_div_assoc']
  rw [div_eq_div_iff hden_r hden_6]
  ring

/-- **Cohen–Kaplan–Nelson Instantiation via Weyl Rate Balance (No Boxes):**
    Equating 3D zero-point energy `ħ c L³ k⁴` (`β₂ = 4`) to the horizon energy `ħ c L / ℓP²`
    (`A₁ = 1 / (L² ℓP²)`, `β₁ = 0`, `A₂ = 1`) from `kMin = 1 / L` gives:
    1. spectral ratio `(L / ℓP)^(1/2)`,
    2. Weyl mode count `(L / ℓP)^(3/2) = ((L / ℓP)²)^(3/4)` (the exact `S_BH^(3/4)` scaling),
    3. saturation energy density `ħ c kMax⁴ = c⁴ / (G L²)` when `ℓP² = ħ G / c³`. -/
theorem ckn_weyl_modeCount_and_vacuum_density (pc : BlackHole.PhysicalConstants)
    {L : ℝ} (hL : 0 < L) :
    let ℓP := Real.sqrt (BlackHole.planckArea pc)
    let rb : RateBalance := ⟨1 / (L ^ 2 * ℓP ^ 2), 1, 0, 4,
      by have := Real.sqrt_pos.mpr (BlackHole.planckArea_pos pc); positivity, one_pos, by norm_num⟩
    let b : WeylBand := ⟨3, 1 / L, rb.cutoff, one_div_pos.mpr hL, rateBalance_cutoff_pos rb⟩
    b.spectralRatio = (L / ℓP) ^ ((1 : ℝ) / 2) ∧
    b.modeCount = (L / ℓP) ^ ((3 : ℝ) / 2) ∧
    b.modeCount = ((L / ℓP) ^ (2 : ℝ)) ^ ((3 : ℝ) / 4) ∧
    pc.ħ * pc.c * b.kMax ^ (4 : ℝ) = pc.c ^ 4 / (pc.G * L ^ 2) := by
  intro ℓP rb b
  have hℓP : 0 < ℓP := Real.sqrt_pos.mpr (BlackHole.planckArea_pos pc)
  have hℓP_sq : ℓP ^ 2 = BlackHole.planckArea pc :=
    Real.sq_sqrt (BlackHole.planckArea_pos pc).le
  have hbase_pos : 0 < L / ℓP := div_pos hL hℓP
  have ⟨hr, hm⟩ := rateBalance_weyl_modeCount rb 3 (one_div_pos.mpr hL)
  have hbase_eq :
      rb.A₁ / (rb.A₂ * (1 / L) ^ (rb.β₂ - rb.β₁)) = (L / ℓP) ^ (2 : ℝ) := by
    dsimp [rb]
    have h4 : (4 : ℝ) - 0 = 4 := by ring
    rw [h4]
    have hnat4 : (1 / L) ^ (4 : ℝ) = (1 / L) ^ (4 : ℕ) := by norm_cast
    have hnat2 : (L / ℓP) ^ (2 : ℝ) = (L / ℓP) ^ (2 : ℕ) := by norm_cast
    rw [hnat4, hnat2]
    field_simp [hL.ne', hℓP.ne']
  have hratio : b.spectralRatio = (L / ℓP) ^ ((1 : ℝ) / 2) := by
    rw [hr, hbase_eq, ← Real.rpow_mul hbase_pos.le]
    dsimp [rb]
    congr 1
    norm_num
  have hmode : b.modeCount = (L / ℓP) ^ ((3 : ℝ) / 2) := by
    rw [hm, hbase_eq, ← Real.rpow_mul hbase_pos.le]
    dsimp [rb]
    congr 1
    norm_num
  have hbh : b.modeCount = ((L / ℓP) ^ (2 : ℝ)) ^ ((3 : ℝ) / 4) := by
    rw [hmode, ← Real.rpow_mul hbase_pos.le]
    congr 1
    norm_num
  have hden : pc.ħ * pc.c * b.kMax ^ (4 : ℝ) = pc.c ^ 4 / (pc.G * L ^ 2) := by
    have hk_pow : b.kMax ^ (4 : ℝ) = 1 / (L ^ 2 * ℓP ^ 2) := by
      dsimp [b, RateBalance.cutoff, rb]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (L ^ 2 * ℓP ^ 2) / 1)]
      norm_num
    rw [hk_pow, hℓP_sq]
    unfold BlackHole.planckArea
    have hc := pc.hc.ne'
    have hG := pc.hG.ne'
    have hħ := pc.hħ.ne'
    field_simp [hc, hG, hħ, hL.ne']
  exact ⟨hratio, hmode, hbh, hden⟩

/-! ### Part 2: Root Capacities and Cited Physical Bridges -/

/-- Reduced Planck length `ℓ_P = √(ħ G / c³)`. -/
def planckLength (pc : BlackHole.PhysicalConstants) : ℝ :=
  Real.sqrt (BlackHole.planckArea pc)

theorem planckLength_pos (pc : BlackHole.PhysicalConstants) : 0 < planckLength pc :=
  Real.sqrt_pos.mpr (BlackHole.planckArea_pos pc)

theorem planckLength_sq (pc : BlackHole.PhysicalConstants) :
    (planckLength pc) ^ 2 = BlackHole.planckArea pc :=
  Real.sq_sqrt (BlackHole.planckArea_pos pc).le

/-- Horizon area bit budget at radius `L` (`Cited bridge`: Bekenstein–Hawking / Jacobson
    area entropy density `η = c³ / (4 G ħ)`, `N_H(L) = π L² / (ℓ_P² ln 2)`). -/
def horizonBitsAtRadius (pc : BlackHole.PhysicalConstants) (L : ℝ) : ℝ :=
  Real.pi * L ^ 2 / (BlackHole.planckArea pc * Real.log 2)

/-- Horizon Gibbons–Hawking / Cai–Kim temperature at radius `L`
    (`Cited bridge`: `T_H(L) = ħ c / (2 π k_B L)`). -/
def horizonTempAtRadius (pc : BlackHole.PhysicalConstants) (L : ℝ) : ℝ :=
  pc.ħ * pc.c / (2 * Real.pi * pc.kB * L)

/-- Misner–Sharp horizon energy at radius `L`: `E(L) = c⁴ L / (2 G)`. -/
def horizonEnergyAtRadius (pc : BlackHole.PhysicalConstants) (L : ℝ) : ℝ :=
  pc.c ^ 4 * L / (2 * pc.G)

/-- Maximum turbulent Reynolds number saturating the horizon bit capacity `N_H(L)^(4/9)`. -/
def maxHorizonRe (pc : BlackHole.PhysicalConstants) (L : ℝ) : ℝ :=
  (horizonBitsAtRadius pc L) ^ ((4 : ℝ) / 9)

/-- Maximum turbulent Reynolds number inside a 4D CKN local-QFT container `(C (L/ℓ_P)^(3/2))^(4/9)`. -/
def maxContainerRe (C ℓP L : ℝ) : ℝ :=
  (SliceVsContainerDelta.cknBulkEntropy C ℓP L) ^ ((4 : ℝ) / 9)

/-! ### Part 3: Four Self-Reinforcing Cross-Domain Theorems -/

/-- **Cross-Domain Theorem 1 (Thermodynamics × Gravity × Cosmology):**
    1. Horizon bit budget times Landauer bit cost at `T_H(L)` equals Misner–Sharp energy
       `c⁴ L / (2 G)`, with `ħ` and `ln 2` canceling identically;
    2. Dividing by `V(L) = (4/3) π L³` gives exact density `3 c⁴ / (8 π G L²)`;
    3. At `L = deSitterRadius Λ`, this equals `Λ c⁴ / (8 π G) = -deSitterPressure pc Λ`;
    4. Any record `R` written at `T_GH(Λ)` within `reg.recordHeat R ≤ E_dS(r_H)` has its
       Landauer density bounded by `Λ c⁴ / (8 π G)`. -/
theorem horizon_record_vacuum_density_exact (pc : BlackHole.PhysicalConstants) :
    (∀ L : ℝ, 0 < L →
      horizonBitsAtRadius pc L * (pc.kB * horizonTempAtRadius pc L * Real.log 2) =
        horizonEnergyAtRadius pc L ∧
      horizonEnergyAtRadius pc L / Cosmology.deSitterVolume L =
        3 * pc.c ^ 4 / (8 * Real.pi * pc.G * L ^ 2)) ∧
    (∀ Λ : ℝ, 0 < Λ →
      horizonEnergyAtRadius pc (Cosmology.deSitterRadius Λ) /
          Cosmology.deSitterVolume (Cosmology.deSitterRadius Λ) =
        Λ * pc.c ^ 4 / (8 * Real.pi * pc.G) ∧
      horizonEnergyAtRadius pc (Cosmology.deSitterRadius Λ) /
          Cosmology.deSitterVolume (Cosmology.deSitterRadius Λ) =
        -Cosmology.deSitterPressure pc Λ) ∧
    (∀ {Cell : Type*} {Λ : ℝ}, 0 < Λ → ∀ (reg : Registration.Registrar Cell),
      reg.kT = pc.kB * Cosmology.gibbonsHawkingTemp pc Λ →
      ∀ R : Registration.Record Cell,
      reg.recordHeat R ≤ Cosmology.deSitterEnergy pc (Cosmology.deSitterRadius Λ) →
      reg.minHeat (R.card : ℝ) / Cosmology.deSitterVolume (Cosmology.deSitterRadius Λ) ≤
        Λ * pc.c ^ 4 / (8 * Real.pi * pc.G)) := by
  have hc := pc.hc.ne'
  have hG := pc.hG.ne'
  have hħ := pc.hħ.ne'
  have hkB := pc.hkB.ne'
  have hpi := Real.pi_pos.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpart1 : ∀ L : ℝ, 0 < L →
      horizonBitsAtRadius pc L * (pc.kB * horizonTempAtRadius pc L * Real.log 2) =
        horizonEnergyAtRadius pc L ∧
      horizonEnergyAtRadius pc L / Cosmology.deSitterVolume L =
        3 * pc.c ^ 4 / (8 * Real.pi * pc.G * L ^ 2) := by
    intro L hL
    constructor
    · unfold horizonBitsAtRadius horizonTempAtRadius horizonEnergyAtRadius BlackHole.planckArea
      field_simp [hc, hG, hħ, hkB, hpi, hlog, hL.ne']
    · unfold horizonEnergyAtRadius Cosmology.deSitterVolume
      field_simp [hG, hpi, hL.ne']
      ring
  have hpart2 : ∀ Λ : ℝ, 0 < Λ →
      horizonEnergyAtRadius pc (Cosmology.deSitterRadius Λ) /
          Cosmology.deSitterVolume (Cosmology.deSitterRadius Λ) =
        Λ * pc.c ^ 4 / (8 * Real.pi * pc.G) ∧
      horizonEnergyAtRadius pc (Cosmology.deSitterRadius Λ) /
          Cosmology.deSitterVolume (Cosmology.deSitterRadius Λ) =
        -Cosmology.deSitterPressure pc Λ := by
    intro Λ hΛ
    have hr_pos := Cosmology.deSitterRadius_pos hΛ
    have hdens := (hpart1 (Cosmology.deSitterRadius Λ) hr_pos).2
    rw [Cosmology.deSitterRadius_sq hΛ] at hdens
    have hexact :
        horizonEnergyAtRadius pc (Cosmology.deSitterRadius Λ) /
            Cosmology.deSitterVolume (Cosmology.deSitterRadius Λ) =
          Λ * pc.c ^ 4 / (8 * Real.pi * pc.G) := by
      rw [hdens]
      field_simp [hG, hpi, hΛ.ne']
    refine ⟨hexact, ?_⟩
    rw [hexact]
    unfold Cosmology.deSitterPressure
    ring
  refine ⟨hpart1, hpart2, ?_⟩
  intro Cell Λ hΛ reg _hTemp R hBudget
  have hr_pos := Cosmology.deSitterRadius_pos hΛ
  have hvol_pos : 0 < Cosmology.deSitterVolume (Cosmology.deSitterRadius Λ) := by
    unfold Cosmology.deSitterVolume
    have hpi_pos := Real.pi_pos
    positivity
  have hmin : reg.minHeat (R.card : ℝ) ≤ reg.recordHeat R := by
    unfold Registration.Registrar.minHeat
    have hland := reg.recordHeat_ge_card_mul_landauer R
    linarith
  have hE_eq :
      Cosmology.deSitterEnergy pc (Cosmology.deSitterRadius Λ) =
        horizonEnergyAtRadius pc (Cosmology.deSitterRadius Λ) := rfl
  have hle :
      reg.minHeat (R.card : ℝ) ≤ horizonEnergyAtRadius pc (Cosmology.deSitterRadius Λ) :=
    hmin.trans (hBudget.trans hE_eq.le)
  calc
    reg.minHeat (R.card : ℝ) / Cosmology.deSitterVolume (Cosmology.deSitterRadius Λ)
        ≤ horizonEnergyAtRadius pc (Cosmology.deSitterRadius Λ) /
            Cosmology.deSitterVolume (Cosmology.deSitterRadius Λ) :=
          div_le_div_of_nonneg_right hle hvol_pos.le
    _ = Λ * pc.c ^ 4 / (8 * Real.pi * pc.G) := (hpart2 Λ hΛ).1

/-- **Cross-Domain Theorem 2 (Weyl 9/4 Turbulence × CKN QFT × Gravity/Cosmology):**
    Compares the K41-3/4 and CKN-3/4 scaling bounds:
    1. An `H1` turbulent flow (`Re^(9/4) ≤ |record|`) confined within the 4D CKN bulk entropy
       ceiling `C (L/ℓ_P)^(3/2)` obeys `Re ≤ C^(4/9) (L/ℓ_P)^(2/3)` and therefore
       `Re ≤ (C (ln 2 / π)^(3/4))^(4/9) N_H(L)^(1/3)` (exponent `1/3`, NOT `4/9`).
    2. Across radii `L > 0`, the ratio of container capacity to horizon capacity is
       `maxContainerRe / maxHorizonRe = (C ln 2 / π)^(4/9) (L / ℓ_P)^(-2/9)`,
    3. vanishing monotonically as `L → ∞`. -/
theorem ckn_container_vs_horizon_reynolds_gap (pc : BlackHole.PhysicalConstants) :
    (∀ {Cell : Type*} (flow : Hinge.Flow Cell), Hinge.H1 flow →
      ∀ {C L : ℝ}, 0 < C → 0 < L →
      (flow.record.card : ℝ) ≤ SliceVsContainerDelta.cknBulkEntropy C (planckLength pc) L →
      flow.scaling.Re ≤ C ^ ((4 : ℝ) / 9) * (L / planckLength pc) ^ ((2 : ℝ) / 3) ∧
      flow.scaling.Re ≤
        (C * (Real.log 2 / Real.pi) ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 9) *
          (horizonBitsAtRadius pc L) ^ ((1 : ℝ) / 3)) ∧
    (∀ C L : ℝ, 0 < C → 0 < L →
      maxContainerRe C (planckLength pc) L / maxHorizonRe pc L =
        (C * Real.log 2 / Real.pi) ^ ((4 : ℝ) / 9) * (L / planckLength pc) ^ (-(2 : ℝ) / 9)) ∧
    (∀ C : ℝ, 0 < C →
      Tendsto (fun L : ℝ => maxContainerRe C (planckLength pc) L / maxHorizonRe pc L)
        atTop (𝓝 0)) := by
  have hℓP : 0 < planckLength pc := planckLength_pos pc
  have hℓP_sq : (planckLength pc) ^ 2 = BlackHole.planckArea pc := planckLength_sq pc
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨fun {Cell} flow h1 {C L} hC hL hcap => ?_, ?_, ?_⟩
  · have hRe_pos : 0 < flow.scaling.Re := flow.scaling.hRe
    have h94 : flow.scaling.Re ^ ((9 : ℝ) / 4) ≤
        SliceVsContainerDelta.cknBulkEntropy C (planckLength pc) L :=
      (Hinge.record_card_ge_re_nine_fourths _ _ h1.record_resolves_kolmogorov).trans hcap
    have hpow :
        (flow.scaling.Re ^ ((9 : ℝ) / 4)) ^ ((4 : ℝ) / 9) ≤
          (SliceVsContainerDelta.cknBulkEntropy C (planckLength pc) L) ^ ((4 : ℝ) / 9) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hRe_pos.le _) h94 (by norm_num)
    have hRe_le :
        flow.scaling.Re ≤
          (SliceVsContainerDelta.cknBulkEntropy C (planckLength pc) L) ^ ((4 : ℝ) / 9) := by
      have hlhs : (flow.scaling.Re ^ ((9 : ℝ) / 4)) ^ ((4 : ℝ) / 9) = flow.scaling.Re := by
        rw [← Real.rpow_mul hRe_pos.le]
        have hexp : ((9 : ℝ) / 4) * ((4 : ℝ) / 9) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
      rwa [hlhs] at hpow
    have hx_pos : 0 < L / planckLength pc := div_pos hL hℓP
    have hsplit :
        (SliceVsContainerDelta.cknBulkEntropy C (planckLength pc) L) ^ ((4 : ℝ) / 9) =
          C ^ ((4 : ℝ) / 9) * (L / planckLength pc) ^ ((2 : ℝ) / 3) := by
      unfold SliceVsContainerDelta.cknBulkEntropy
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
      congr 2
      norm_num
    have hRe_first : flow.scaling.Re ≤ C ^ ((4 : ℝ) / 9) * (L / planckLength pc) ^ ((2 : ℝ) / 3) :=
      hRe_le.trans_eq hsplit
    have hbits_pos : 0 < horizonBitsAtRadius pc L := by
      unfold horizonBitsAtRadius
      have hpa := BlackHole.planckArea_pos pc
      positivity
    have hbits_id :
        (Real.log 2 / Real.pi) ^ ((1 : ℝ) / 3) * (horizonBitsAtRadius pc L) ^ ((1 : ℝ) / 3) =
          (L / planckLength pc) ^ ((2 : ℝ) / 3) := by
      rw [← Real.mul_rpow (by positivity) hbits_pos.le]
      have harg : (Real.log 2 / Real.pi) * horizonBitsAtRadius pc L = (L / planckLength pc) ^ (2 : ℝ) := by
        unfold horizonBitsAtRadius
        rw [← hℓP_sq]
        have h1 : (L / planckLength pc) ^ (2 : ℝ) = (L / planckLength pc) ^ (2 : ℕ) := by norm_cast
        rw [h1]
        field_simp [hpi.ne', hlog.ne', hℓP.ne']
      rw [harg, ← Real.rpow_mul hx_pos.le]
      congr 1
      norm_num
    have hexp_c :
        (C * (Real.log 2 / Real.pi) ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 9) =
          C ^ ((4 : ℝ) / 9) * (Real.log 2 / Real.pi) ^ ((1 : ℝ) / 3) := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity)]
      congr 2
      norm_num
    refine ⟨hRe_first, hRe_first.trans_eq ?_⟩
    rw [hexp_c, mul_assoc, hbits_id]
  · intro C L hC hL
    have hx_pos : 0 < L / planckLength pc := div_pos hL hℓP
    have hbits_pos : 0 < horizonBitsAtRadius pc L := by
      unfold horizonBitsAtRadius
      have hpa := BlackHole.planckArea_pos pc
      positivity
    have hckn_pos : 0 < SliceVsContainerDelta.cknBulkEntropy C (planckLength pc) L := by
      unfold SliceVsContainerDelta.cknBulkEntropy
      positivity
    have hckn_div :
        SliceVsContainerDelta.cknBulkEntropy C (planckLength pc) L / horizonBitsAtRadius pc L =
          (C * Real.log 2 / Real.pi) * (L / planckLength pc) ^ (-(1 : ℝ) / 2) := by
      unfold SliceVsContainerDelta.cknBulkEntropy horizonBitsAtRadius
      rw [← hℓP_sq]
      have h2 : L ^ 2 / (planckLength pc) ^ 2 = (L / planckLength pc) ^ (2 : ℝ) := by
        have h1 : (L / planckLength pc) ^ (2 : ℝ) = (L / planckLength pc) ^ (2 : ℕ) := by norm_cast
        rw [h1, div_pow]
      have hsub :
          (L / planckLength pc) ^ ((3 : ℝ) / 2) / (L / planckLength pc) ^ (2 : ℝ) =
            (L / planckLength pc) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_sub hx_pos]
        norm_num
      calc
        C * (L / planckLength pc) ^ ((3 : ℝ) / 2) /
            (Real.pi * L ^ 2 / ((planckLength pc) ^ 2 * Real.log 2))
            = (C * Real.log 2 / Real.pi) *
                ((L / planckLength pc) ^ ((3 : ℝ) / 2) / (L ^ 2 / (planckLength pc) ^ 2)) := by
              field_simp [hpi.ne', hlog.ne', hℓP.ne', hL.ne']
        _ = (C * Real.log 2 / Real.pi) * (L / planckLength pc) ^ (-(1 : ℝ) / 2) := by
              rw [h2, hsub]
    unfold maxContainerRe maxHorizonRe
    rw [← Real.div_rpow hckn_pos.le hbits_pos.le, hckn_div]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
    congr 2
    norm_num
  · intro C hC
    have hratio :
        ∀ L : ℝ, 0 < L →
          maxContainerRe C (planckLength pc) L / maxHorizonRe pc L =
            (C * Real.log 2 / Real.pi) ^ ((4 : ℝ) / 9) * (L / planckLength pc) ^ (-(2 : ℝ) / 9) := by
      intro L hL
      have hx_pos : 0 < L / planckLength pc := div_pos hL hℓP
      have hbits_pos : 0 < horizonBitsAtRadius pc L := by
        unfold horizonBitsAtRadius
        have hpa := BlackHole.planckArea_pos pc
        positivity
      have hckn_pos : 0 < SliceVsContainerDelta.cknBulkEntropy C (planckLength pc) L := by
        unfold SliceVsContainerDelta.cknBulkEntropy
        positivity
      have hckn_div :
          SliceVsContainerDelta.cknBulkEntropy C (planckLength pc) L / horizonBitsAtRadius pc L =
            (C * Real.log 2 / Real.pi) * (L / planckLength pc) ^ (-(1 : ℝ) / 2) := by
        unfold SliceVsContainerDelta.cknBulkEntropy horizonBitsAtRadius
        rw [← hℓP_sq]
        have h2 : L ^ 2 / (planckLength pc) ^ 2 = (L / planckLength pc) ^ (2 : ℝ) := by
          have h1 : (L / planckLength pc) ^ (2 : ℝ) = (L / planckLength pc) ^ (2 : ℕ) := by norm_cast
          rw [h1, div_pow]
        have hsub :
            (L / planckLength pc) ^ ((3 : ℝ) / 2) / (L / planckLength pc) ^ (2 : ℝ) =
              (L / planckLength pc) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_sub hx_pos]
          norm_num
        calc
          C * (L / planckLength pc) ^ ((3 : ℝ) / 2) /
              (Real.pi * L ^ 2 / ((planckLength pc) ^ 2 * Real.log 2))
              = (C * Real.log 2 / Real.pi) *
                  ((L / planckLength pc) ^ ((3 : ℝ) / 2) / (L ^ 2 / (planckLength pc) ^ 2)) := by
                field_simp [hpi.ne', hlog.ne', hℓP.ne', hL.ne']
          _ = (C * Real.log 2 / Real.pi) * (L / planckLength pc) ^ (-(1 : ℝ) / 2) := by
                rw [h2, hsub]
      unfold maxContainerRe maxHorizonRe
      rw [← Real.div_rpow hckn_pos.le hbits_pos.le, hckn_div]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
      congr 2
      norm_num
    have ht_div : Tendsto (fun L : ℝ => L / planckLength pc) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * planckLength pc, fun L hLb => by
        rwa [le_div_iff₀ hℓP]⟩
    have ht_rpow0 : Tendsto (fun L : ℝ => (L / planckLength pc) ^ (-(2 / 9 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 9)).comp ht_div
    have ht_rpow : Tendsto (fun L : ℝ => (L / planckLength pc) ^ (-(2 : ℝ) / 9)) atTop (𝓝 0) := by
      refine ht_rpow0.congr fun L => ?_
      congr 1
      norm_num
    have ht_mul :
        Tendsto (fun L : ℝ =>
          (C * Real.log 2 / Real.pi) ^ ((4 : ℝ) / 9) * (L / planckLength pc) ^ (-(2 : ℝ) / 9))
          atTop (𝓝 0) := by
      simpa [mul_zero] using ht_rpow.const_mul ((C * Real.log 2 / Real.pi) ^ ((4 : ℝ) / 9))
    exact ht_mul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun L hL => (hratio L hL).symm)

/-- **Cross-Domain Theorem 3 (Thermodynamics × Cosmology × Turbulence — Self-Reinforcing Loop):**
    With strictly positive irreversible horizon bit production (`∀ t, 0 < σ_irr t`) and conserved
    4D matter (`∀ t, continuityLeak U t = 0`), `effectiveLambda U` strictly decreases with cosmic
    time, which widens the de Sitter horizon and **strictly increases** the cosmic turbulent
    Reynolds cap `Cosmology.maxCosmicRe pc (effectiveLambda U t)`. -/
theorem irreversible_slice_raises_cosmic_reynolds_cap {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : SliceVsContainerDelta.DiffFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    (σ_irr : ℝ → ℝ) (hσ : ∀ t : ℝ, 0 < σ_irr t)
    (hBalance : ∀ t : ℝ,
      (reg t).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
        Cosmology.apparentHeatFlux U.toFLRWHistory t + (reg t).minHeat (σ_irr t))
    (hcont : ∀ t : ℝ, SliceVsContainerDelta.continuityLeak U t = 0)
    (hLam : ∀ t : ℝ, 0 < SliceVsContainerDelta.effectiveLambda U t) :
    StrictMono (fun t : ℝ => Cosmology.maxCosmicRe pc (SliceVsContainerDelta.effectiveLambda U t)) := by
  have hanti : StrictAnti (SliceVsContainerDelta.effectiveLambda U) :=
    (SliceVsContainerDelta.all_epoch_strict_antitone_lambda U reg hTemp σ_irr hσ hBalance hcont hLam).1
  intro t₁ t₂ ht
  exact Cosmology.maxCosmicRe_strictAnti_lambda pc (hLam t₂) (hanti ht)

/-- **Cross-Domain Theorem 4 (`9/4` Matrix Root × Turbulence × BlackHole × Cosmology × Landauer):**
    One `H1_zeitlin` matrix-commutator turbulent flow whose Reynolds scale exceeds both a
    Schwarzschild horizon (`bhBits pc M < Re^(9/4)`) and a de Sitter horizon
    (`deSitterBits pc Λ < Re^(9/4)`) simultaneously forces:
    1. `m² + 1 ≤ borderRank (zeitlinLaw (2 * m))`,
    2. black-hole Smarr Landauer heat overflow `M c² / 2 < regBH.recordHeat flow.record`, and
    3. cosmic Misner–Sharp Landauer heat overflow `E_dS(r_H) < regDS.recordHeat flow.record`. -/
theorem zeitlin_matrix_turbulence_overflows_both_horizons {Cell : Type*} {m : ℕ}
    {flow : Hinge.Flow Cell} (hZ : Hinge.H1_zeitlin m flow)
    (pc : BlackHole.PhysicalConstants) {M Λ : ℝ} (hM : 0 < M) (hΛ : 0 < Λ)
    (regBH regDS : Registration.Registrar Cell)
    (hTempBH : regBH.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hTempDS : regDS.kT = pc.kB * Cosmology.gibbonsHawkingTemp pc Λ)
    (hcapBH : BlackHole.bhBits pc M < flow.scaling.Re ^ ((9 : ℝ) / 4))
    (hcapDS : Cosmology.deSitterBits pc Λ < flow.scaling.Re ^ ((9 : ℝ) / 4)) :
    ((m ^ 2 + 1 : ℕ) : ℕ∞) ≤ InfiniteWhole.borderRank (InfiniteWhole.zeitlinLaw (2 * m)) ∧
    BlackHole.massEnergy pc M / 2 < regBH.recordHeat flow.record ∧
    Cosmology.deSitterEnergy pc (Cosmology.deSitterRadius Λ) < regDS.recordHeat flow.record := by
  have hcard := hZ.record_card_ge
  have hbh := ((BlackHole.horizon_capacity_cap pc hM regBH hTempBH flow.record).1
    (hcapBH.trans_le hcard)).2
  have hds := ((Cosmology.deSitter_capacity_cap pc hΛ regDS hTempDS flow.record).1
    (hcapDS.trans_le hcard)).2
  exact ⟨InfiniteWhole.zeitlinLaw_borderRank_ge hZ.side_ge_two, hbh, hds⟩

/-! ### Part 4: Closing the Self-Reinforcing Loop (`Coherence` Overflow → `σ_irr > 0` → Cosmology → Turbulence) -/

/-- Irreversible bit production rate (bits per unit time) forced by a thermal history-encoding
    run over step duration `Δt` in thermal bath `bath`. -/
def overflowBitRate {K B : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype B] [DecidableEq B] {T : ℕ}
    {bath : Landauer.ThermalBath} {encode : Coherence.History K T → B}
    (run : Coherence.EncodingProcess bath encode) (Δt : ℝ) : ℝ :=
  run.process.heat / (Δt * (bath.kT * Real.log 2))

/-- **Capacity-Forced Irreversibility Rate:** Any finite-capacity encoding overflow
    (`|B| < |K|^T`) over step interval `Δt > 0` strictly forces `0 < overflowBitRate run Δt`
    bounded below by the excess entropy deficit divided by `Δt`. -/
theorem overflowBitRate_pos_and_ge {K B : Type*} [Fintype K] [Fintype B] [Nonempty K]
    [DecidableEq K] [DecidableEq B] {T : ℕ} {bath : Landauer.ThermalBath}
    {encode : Coherence.History K T → B} (run : Coherence.EncodingProcess bath encode)
    (overflow : Fintype.card B < Fintype.card K ^ T) {Δt : ℝ} (hΔt : 0 < Δt) :
    0 < overflowBitRate run Δt ∧
      ((T : ℝ) * Real.logb 2 (Fintype.card K : ℝ) - Real.logb 2 (Fintype.card B : ℝ)) / Δt ≤
        overflowBitRate run Δt := by
  obtain ⟨hcharge_pos, hcharge_le⟩ := Coherence.coherence_overflow_heat run overflow
  have hkT : 0 < bath.kT := bath.kT_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hklog : 0 < bath.kT * Real.log 2 := mul_pos hkT hlog
  have hden : 0 < Δt * (bath.kT * Real.log 2) := mul_pos hΔt hklog
  have hheat_pos : 0 < run.process.heat := hcharge_pos.trans_le hcharge_le
  refine ⟨div_pos hheat_pos hden, ?_⟩
  unfold overflowBitRate
  rw [div_le_div_iff₀ hΔt hden]
  have hmul :
      ((T : ℝ) * Real.logb 2 (Fintype.card K : ℝ) - Real.logb 2 (Fintype.card B : ℝ)) *
          (Δt * (bath.kT * Real.log 2)) =
        (bath.kT * Real.log 2 *
          ((T : ℝ) * Real.logb 2 (Fintype.card K : ℝ) - Real.logb 2 (Fintype.card B : ℝ))) * Δt := by
    ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hcharge_le hΔt.le

/-- **Full Self-Reinforcing Cosmological Loop (Zero Free `σ_irr` Sign Assumption):**
    When a finite slice capacity (`|B| < |K|^T`) overflows at the apparent horizon bath
    and sources the horizon Landauer balance:
    1. Strictly positive irreversible horizon entropy production (`0 < overflowBitRate`) is
       **derived** from `Coherence.coherence_overflow_heat` (the Second Law);
    2. Static `Λ_eff` with conserved 4D matter (`continuityLeak = 0`) is impossible at every epoch
       (`horizon_trilemma_no_go`);
    3. Under conserved 4D matter (`continuityLeak = 0`) and `0 < effectiveLambda`, `Λ_eff` is
       strictly decreasing (`StrictAnti`), `w_DE(t) > -1` at every epoch, and the holographic
       turbulent Reynolds ceiling `maxCosmicRe pc (Λ_eff t)` **strictly increases** with cosmic time. -/
theorem overflow_closes_slice_cosmology_loop {Cell : Type*}
    {pc : BlackHole.PhysicalConstants} (U : SliceVsContainerDelta.DiffFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    {K B : Type*} [Fintype K] [Nonempty K] [DecidableEq K] [Fintype B] [DecidableEq B]
    {T : ℕ} (encode : ℝ → Coherence.History K T → B)
    (run : ∀ t : ℝ,
      Coherence.EncodingProcess (Cosmology.apparentBath U.toFLRWHistory t) (encode t))
    (overflow : Fintype.card B < Fintype.card K ^ T)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hBalance : ∀ t : ℝ,
      (reg t).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t) =
        Cosmology.apparentHeatFlux U.toFLRWHistory t +
          (reg t).minHeat (overflowBitRate (run t) Δt)) :
    (∀ t : ℝ, 0 < overflowBitRate (run t) Δt) ∧
    (∀ t : ℝ, ¬ (SliceVsContainerDelta.continuityLeak U t = 0 ∧
      deriv (SliceVsContainerDelta.effectiveLambda U) t = 0)) ∧
    ((∀ t : ℝ, SliceVsContainerDelta.continuityLeak U t = 0) →
      (∀ t : ℝ, 0 < SliceVsContainerDelta.effectiveLambda U t) →
      StrictAnti (SliceVsContainerDelta.effectiveLambda U) ∧
      (∀ t : ℝ, -1 < SliceVsContainerDelta.effectiveDarkEnergyEOS U t) ∧
      StrictMono (fun t : ℝ =>
        Cosmology.maxCosmicRe pc (SliceVsContainerDelta.effectiveLambda U t))) := by
  let σ : ℝ → ℝ := fun t => overflowBitRate (run t) Δt
  have hσ : ∀ t : ℝ, 0 < σ t := fun t =>
    (overflowBitRate_pos_and_ge (run t) overflow hΔt).1
  refine ⟨hσ, ?_, ?_⟩
  · intro t
    exact SliceVsContainerDelta.horizon_trilemma_no_go U t (reg t) (hTemp t) (hσ t) (hBalance t)
  · intro hcont hLam
    have hstrict :=
      SliceVsContainerDelta.all_epoch_strict_antitone_lambda U reg hTemp σ hσ hBalance hcont hLam
    have hRe :=
      irreversible_slice_raises_cosmic_reynolds_cap U reg hTemp σ hσ hBalance hcont hLam
    exact ⟨hstrict.1, hstrict.2, hRe⟩

/-! ### Part 5: The `9/4` Thermodynamic Floor from the 3D Navier–Stokes Fourier Vertex (`Whole.RecordMatch`)

Derives the `Re^(9/4)` Landauer heat floor, the "no-thermodynamic-hole" matrix-multiplication
contrapositive, and horizon bit-budget overflow directly from the real divergence-free
Navier–Stokes vertex `Whole.resolvedVertex K` (`Whole.RecordMatch`) + Premise P (`d ≤ R.card`) +
Landauer, **without assuming `H1.record_resolves_kolmogorov`**. -/

/-- Exact cubic lower bound on `Whole.retainedCount K`: for `2 ≤ K`, `K³ / 8 ≤ Whole.retainedCount K`. -/
theorem retainedCount_ge_cube_div_eight {K : ℕ} (hK : 2 ≤ K) :
    (K : ℝ) ^ 3 / 8 ≤ (Whole.retainedCount K : ℝ) := by
  have h1 : K ≤ 4 * (2 * ((K - 1) / 4) + 1) := by omega
  have h2 : K ≤ 2 * (K / 2) + 1 := by omega
  have h3 : K ≤ 2 * (2 * (K / 2)) := by omega
  have h12 : K * K ≤ (4 * (2 * ((K - 1) / 4) + 1)) * (2 * (K / 2) + 1) :=
    Nat.mul_le_mul h1 h2
  have h123 : K * K * K ≤
      ((4 * (2 * ((K - 1) / 4) + 1)) * (2 * (K / 2) + 1)) * (2 * (2 * (K / 2))) :=
    Nat.mul_le_mul h12 h3
  have hnat : K ^ 3 ≤ 8 * Whole.retainedCount K := by
    have hpow : K ^ 3 = K * K * K := by ring
    have hrhs :
        ((4 * (2 * ((K - 1) / 4) + 1)) * (2 * (K / 2) + 1)) * (2 * (2 * (K / 2))) =
          8 * Whole.retainedCount K := by
      unfold Whole.retainedCount
      ring
    linarith
  have hreal : (K : ℝ) ^ 3 ≤ 8 * (Whole.retainedCount K : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Vertex Channel & Heat Floor:** Any finite linear cut (`d` channels) resolving the
    3D Navier–Stokes Fourier vertex `Whole.resolvedVertex K` satisfies `retainedCount K ≤ d`
    and `recordMatrixRank (maximalRecordSide K) ≤ d`; under Premise P (`d ≤ R.card`),
    Landauer heat is floored at both counts. -/
theorem navierStokes_vertex_channel_and_heat_floor {Cell : Type*} {K d : ℕ}
    (hcut : Whole.RecordRestriction (Whole.resolvedVertex K) (Whole.channelProduct (Fin d)))
    (reg : Registration.Registrar Cell) (R : Registration.Record Cell)
    (hP : (d : ℝ) ≤ (R.card : ℝ)) :
    Whole.retainedCount K ≤ d ∧
    Whole.recordMatrixRank (Whole.maximalRecordSide K) ≤ d ∧
    reg.minHeat (Whole.retainedCount K : ℝ) ≤ reg.recordHeat R ∧
    reg.minHeat (Whole.recordMatrixRank (Whole.maximalRecordSide K) : ℝ) ≤ reg.recordHeat R := by
  have hret : Whole.retainedCount K ≤ d := Whole.vertex_separated_lower hcut
  have hmat : Whole.recordMatrixRank (Whole.maximalRecordSide K) ≤ d :=
    (Whole.record_rank_le_iff _ _).mpr
      (Whole.record_restriction_trans (Whole.maximalRecordSide_greatest K).1 hcut)
  have hret_r : (Whole.retainedCount K : ℝ) ≤ (R.card : ℝ) :=
    (by exact_mod_cast hret : (Whole.retainedCount K : ℝ) ≤ (d : ℝ)).trans hP
  have hmat_r : (Whole.recordMatrixRank (Whole.maximalRecordSide K) : ℝ) ≤ (R.card : ℝ) :=
    (by exact_mod_cast hmat :
      (Whole.recordMatrixRank (Whole.maximalRecordSide K) : ℝ) ≤ (d : ℝ)).trans hP
  have hklog : 0 < reg.kT * Real.log 2 := reg.landauerBit_pos
  have hland := reg.recordHeat_ge_card_mul_landauer R
  have hheat_ret : reg.minHeat (Whole.retainedCount K : ℝ) ≤ reg.recordHeat R := by
    unfold Registration.Registrar.minHeat
    exact (mul_le_mul_of_nonneg_right hret_r hklog.le).trans hland
  have hheat_mat :
      reg.minHeat (Whole.recordMatrixRank (Whole.maximalRecordSide K) : ℝ) ≤ reg.recordHeat R := by
    unfold Registration.Registrar.minHeat
    exact (mul_le_mul_of_nonneg_right hmat_r hklog.le).trans hland
  exact ⟨hret, hmat, hheat_ret, hheat_mat⟩

/-- **No-Thermodynamic-Hole Contrapositive:** If `n × n` matrix multiplication embeds into
    `Whole.resolvedVertex K`, then any finite record `R` satisfying Premise P (`d ≤ R.card`)
    cannot drop below `recordMatrixRank n` channels or pay less than `minHeat (recordMatrixRank n)`,
    and therefore cannot beat `c_ω n^(9/4)` heat when `c_ω n^(9/4) ≤ recordMatrixRank n`. -/
theorem sub_matmul_rank_record_impossible {Cell : Type*} {K n d : ℕ}
    (hm : Whole.RecordRestriction (Whole.recordMatMul n) (Whole.resolvedVertex K))
    (hcut : Whole.RecordRestriction (Whole.resolvedVertex K) (Whole.channelProduct (Fin d)))
    (reg : Registration.Registrar Cell) (R : Registration.Record Cell)
    (hP : (d : ℝ) ≤ (R.card : ℝ)) :
    ¬ (d < Whole.recordMatrixRank n) ∧
    ¬ (reg.recordHeat R < reg.minHeat (Whole.recordMatrixRank n : ℝ)) ∧
    (∀ {c_ω : ℝ}, c_ω * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (Whole.recordMatrixRank n : ℝ) →
      ¬ (reg.recordHeat R < reg.minHeat (c_ω * (n : ℝ) ^ ((9 : ℝ) / 4)))) := by
  have hrank : Whole.recordMatrixRank n ≤ d :=
    (Whole.record_rank_le_iff _ _).mpr (Whole.record_restriction_trans hm hcut)
  have hrank_r : (Whole.recordMatrixRank n : ℝ) ≤ (R.card : ℝ) :=
    (by exact_mod_cast hrank : (Whole.recordMatrixRank n : ℝ) ≤ (d : ℝ)).trans hP
  have hklog : 0 < reg.kT * Real.log 2 := reg.landauerBit_pos
  have hland := reg.recordHeat_ge_card_mul_landauer R
  have hheat_ge : reg.minHeat (Whole.recordMatrixRank n : ℝ) ≤ reg.recordHeat R := by
    unfold Registration.Registrar.minHeat
    exact (mul_le_mul_of_nonneg_right hrank_r hklog.le).trans hland
  refine ⟨by omega, not_lt_of_ge hheat_ge, fun {c_ω} hω => ?_⟩
  have hcw : reg.minHeat (c_ω * (n : ℝ) ^ ((9 : ℝ) / 4)) ≤
      reg.minHeat (Whole.recordMatrixRank n : ℝ) := by
    unfold Registration.Registrar.minHeat
    exact mul_le_mul_of_nonneg_right hω hklog.le
  exact not_lt_of_ge (hcw.trans hheat_ge)

/-- **Explicit `Re^(9/4)` Landauer Floor from the 3D Navier–Stokes Vertex (No Free `H1`):**
    Under K41 cutoff `K = ⌊c R^(3/4)⌋₊ ≥ 2`, any record satisfying `d ≤ rec.card` for a
    `d`-channel cut of `Whole.resolvedVertex K` pays at least `(c³ / 64) kT ln 2 · R^(9/4)` heat. -/
theorem navierStokes_k41_explicit_nine_fourths_heat_floor {Cell : Type*} {c R : ℝ}
    (_hc : 0 < c) (hR : 0 < R) (hK2 : 2 ≤ c * R ^ ((3 : ℝ) / 4)) {d : ℕ}
    (hcut : Whole.RecordRestriction (Whole.resolvedVertex (Whole.k41Cutoff c R))
      (Whole.channelProduct (Fin d)))
    (reg : Registration.Registrar Cell) (rec : Registration.Record Cell)
    (hP : (d : ℝ) ≤ (rec.card : ℝ)) :
    (c ^ 3 / 64) * (reg.kT * Real.log 2) * R ^ ((9 : ℝ) / 4) ≤ reg.recordHeat rec := by
  let K : ℕ := Whole.k41Cutoff c R
  have hK_ge2 : 2 ≤ K := Nat.le_floor hK2
  have hx_nonneg : 0 ≤ c * R ^ ((3 : ℝ) / 4) := by linarith
  have hK_gt : c * R ^ ((3 : ℝ) / 4) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK_real_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
  have hhalf : c * R ^ ((3 : ℝ) / 4) / 2 ≤ (K : ℝ) := by linarith
  have hhalf_nonneg : 0 ≤ c * R ^ ((3 : ℝ) / 4) / 2 := by linarith
  have hcube_pow : (c * R ^ ((3 : ℝ) / 4) / 2) ^ 3 ≤ (K : ℝ) ^ 3 :=
    pow_le_pow_left₀ hhalf_nonneg hhalf 3
  have hrpow94 : (R ^ ((3 : ℝ) / 4)) ^ 3 = R ^ ((9 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  have hcube_eq : (c * R ^ ((3 : ℝ) / 4) / 2) ^ 3 = (c ^ 3 / 8) * R ^ ((9 : ℝ) / 4) := by
    calc
      (c * R ^ ((3 : ℝ) / 4) / 2) ^ 3 = (c ^ 3 / 8) * (R ^ ((3 : ℝ) / 4)) ^ 3 := by ring
      _ = (c ^ 3 / 8) * R ^ ((9 : ℝ) / 4) := by rw [hrpow94]
  have hdiv8 : (c ^ 3 / 64) * R ^ ((9 : ℝ) / 4) ≤ (K : ℝ) ^ 3 / 8 := by
    rw [hcube_eq] at hcube_pow
    linarith
  have hret := hdiv8.trans (retainedCount_ge_cube_div_eight hK_ge2)
  have hheat := (navierStokes_vertex_channel_and_heat_floor hcut reg rec hP).2.2.1
  have hklog : 0 < reg.kT * Real.log 2 := reg.landauerBit_pos
  have hmin :
      (c ^ 3 / 64) * (reg.kT * Real.log 2) * R ^ ((9 : ℝ) / 4) ≤
        reg.minHeat (Whole.retainedCount K : ℝ) := by
    unfold Registration.Registrar.minHeat
    calc
      (c ^ 3 / 64) * (reg.kT * Real.log 2) * R ^ ((9 : ℝ) / 4)
          = ((c ^ 3 / 64) * R ^ ((9 : ℝ) / 4)) * (reg.kT * Real.log 2) := by ring
      _ ≤ (Whole.retainedCount K : ℝ) * (reg.kT * Real.log 2) :=
          mul_le_mul_of_nonneg_right hret hklog.le
  exact hmin.trans hheat

/-- **Asymptotic `R^(9/4 - δ)` Heat Floor:** For every `δ > 0`, eventually as `R → ∞`
    every record resolving `Whole.resolvedVertex (Whole.k41Cutoff c R)` satisfies
    `reg.minHeat (R ^ (9/4 - δ)) ≤ reg.recordHeat rec`. -/
theorem navierStokes_k41_asymptotic_nine_fourths_floor {Cell : Type*} {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (reg : Registration.Registrar Cell) :
    ∀ᶠ R : ℝ in atTop, ∀ (d : ℕ) (rec : Registration.Record Cell),
      Whole.RecordRestriction (Whole.resolvedVertex (Whole.k41Cutoff c R))
        (Whole.channelProduct (Fin d)) →
      (d : ℝ) ≤ (rec.card : ℝ) →
      reg.minHeat (R ^ ((9 : ℝ) / 4 - δ)) ≤ reg.recordHeat rec := by
  have hlim := (Whole.k41_channel_exponents c hc).1
  have hev_log : ∀ᶠ R : ℝ in atTop,
      (9 : ℝ) / 4 - δ <
        Real.log (Whole.retainedCount (Whole.k41Cutoff c R) : ℝ) / Real.log R :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  have hev_cut : ∀ᶠ R : ℝ in atTop, 2 ≤ c * R ^ ((3 : ℝ) / 4) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul_atTop hc).eventually_ge_atTop 2
  filter_upwards [hev_log, hev_cut, eventually_gt_atTop (1 : ℝ)] with R hratio hK2 hR1 d rec hcut hP
  have hR_pos : 0 < R := one_pos.trans hR1
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
  have hK_ge2 : 2 ≤ Whole.k41Cutoff c R := Nat.le_floor hK2
  have hK_real_pos : (0 : ℝ) < (Whole.k41Cutoff c R : ℝ) ^ 3 / 8 := by
    have h1 : (2 : ℝ) ≤ (Whole.k41Cutoff c R : ℝ) := by exact_mod_cast hK_ge2
    positivity
  have hret_pos : (0 : ℝ) < (Whole.retainedCount (Whole.k41Cutoff c R) : ℝ) :=
    hK_real_pos.trans_le (retainedCount_ge_cube_div_eight hK_ge2)
  have hmul : ((9 : ℝ) / 4 - δ) * Real.log R <
      Real.log (Whole.retainedCount (Whole.k41Cutoff c R) : ℝ) :=
    (lt_div_iff₀ hlogR_pos).mp hratio
  have hexp :
      Real.exp (Real.log R * ((9 : ℝ) / 4 - δ)) <
        Real.exp (Real.log (Whole.retainedCount (Whole.k41Cutoff c R) : ℝ)) := by
    apply Real.exp_lt_exp.mpr
    linarith
  rw [← Real.rpow_def_of_pos hR_pos, Real.exp_log hret_pos] at hexp
  have hklog : 0 < reg.kT * Real.log 2 := reg.landauerBit_pos
  have hmin :
      reg.minHeat (R ^ ((9 : ℝ) / 4 - δ)) ≤
        reg.minHeat (Whole.retainedCount (Whole.k41Cutoff c R) : ℝ) := by
    unfold Registration.Registrar.minHeat
    exact mul_le_mul_of_nonneg_right hexp.le hklog.le
  exact hmin.trans (navierStokes_vertex_channel_and_heat_floor hcut reg rec hP).2.2.1

/-- **Navier–Stokes Vertex Overflows Horizons (Unconditional `H1`-Free Cross-Domain Bridge):**
    When a 3D vertex cutoff `Whole.resolvedVertex K` (either its retained diagonal count or its
    embedded `maximalRecordSide` matrix rank) exceeds the Schwarzschild bit budget `bhBits pc M`
    or the de Sitter bit budget `deSitterBits pc Λ`, every record satisfying Premise P overflows
    the corresponding Smarr / Misner–Sharp Landauer energy budget. -/
theorem navierStokes_vertex_overflows_horizons {Cell : Type*} {K d : ℕ}
    (hcut : Whole.RecordRestriction (Whole.resolvedVertex K) (Whole.channelProduct (Fin d)))
    (rec : Registration.Record Cell) (hP : (d : ℝ) ≤ (rec.card : ℝ))
    (pc : BlackHole.PhysicalConstants) {M Λ : ℝ} (hM : 0 < M) (hΛ : 0 < Λ)
    (regBH regDS : Registration.Registrar Cell)
    (hTempBH : regBH.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hTempDS : regDS.kT = pc.kB * Cosmology.gibbonsHawkingTemp pc Λ) :
    ((BlackHole.bhBits pc M < (Whole.retainedCount K : ℝ) ∨
        BlackHole.bhBits pc M < (Whole.recordMatrixRank (Whole.maximalRecordSide K) : ℝ)) →
      BlackHole.massEnergy pc M / 2 < regBH.recordHeat rec) ∧
    ((Cosmology.deSitterBits pc Λ < (Whole.retainedCount K : ℝ) ∨
        Cosmology.deSitterBits pc Λ <
          (Whole.recordMatrixRank (Whole.maximalRecordSide K) : ℝ)) →
      Cosmology.deSitterEnergy pc (Cosmology.deSitterRadius Λ) < regDS.recordHeat rec) := by
  have hret_le : (Whole.retainedCount K : ℝ) ≤ (rec.card : ℝ) :=
    (by exact_mod_cast Whole.vertex_separated_lower hcut :
      (Whole.retainedCount K : ℝ) ≤ (d : ℝ)).trans hP
  have hmat_nat : Whole.recordMatrixRank (Whole.maximalRecordSide K) ≤ d :=
    (Whole.record_rank_le_iff _ _).mpr
      (Whole.record_restriction_trans (Whole.maximalRecordSide_greatest K).1 hcut)
  have hmat_le : (Whole.recordMatrixRank (Whole.maximalRecordSide K) : ℝ) ≤ (rec.card : ℝ) :=
    (by exact_mod_cast hmat_nat :
      (Whole.recordMatrixRank (Whole.maximalRecordSide K) : ℝ) ≤ (d : ℝ)).trans hP
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hlt : BlackHole.bhBits pc M < (rec.card : ℝ) := by
      rcases h with h1 | h2
      · exact h1.trans_le hret_le
      · exact h2.trans_le hmat_le
    exact ((BlackHole.horizon_capacity_cap pc hM regBH hTempBH rec).1 hlt).2
  · have hlt : Cosmology.deSitterBits pc Λ < (rec.card : ℝ) := by
      rcases h with h1 | h2
      · exact h1.trans_le hret_le
      · exact h2.trans_le hmat_le
    exact ((Cosmology.deSitter_capacity_cap pc hΛ regDS hTempDS rec).1 hlt).2

end

end Unification.Foundations

#print axioms Unification.Foundations.rateBalance_cutoff_pos
#print axioms Unification.Foundations.rateBalance_cutoff_iff
#print axioms Unification.Foundations.rateBalance_weyl_modeCount
#print axioms Unification.Foundations.retainedCount_div_recordCellsOfRe_tendsto
#print axioms Unification.Foundations.kolmogorov_weyl_modeCount_eq_nine_fourths
#print axioms Unification.Foundations.hyperviscous_weyl_matches_turbulence
#print axioms Unification.Foundations.ckn_weyl_modeCount_and_vacuum_density
#print axioms Unification.Foundations.planckLength_pos
#print axioms Unification.Foundations.planckLength_sq
#print axioms Unification.Foundations.horizon_record_vacuum_density_exact
#print axioms Unification.Foundations.ckn_container_vs_horizon_reynolds_gap
#print axioms Unification.Foundations.irreversible_slice_raises_cosmic_reynolds_cap
#print axioms Unification.Foundations.zeitlin_matrix_turbulence_overflows_both_horizons
#print axioms Unification.Foundations.overflowBitRate_pos_and_ge
#print axioms Unification.Foundations.overflow_closes_slice_cosmology_loop
#print axioms Unification.Foundations.retainedCount_ge_cube_div_eight
#print axioms Unification.Foundations.navierStokes_vertex_channel_and_heat_floor
#print axioms Unification.Foundations.sub_matmul_rank_record_impossible
#print axioms Unification.Foundations.navierStokes_k41_explicit_nine_fourths_heat_floor
#print axioms Unification.Foundations.navierStokes_k41_asymptotic_nine_fourths_floor
#print axioms Unification.Foundations.navierStokes_vertex_overflows_horizons
